/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the lane-parallel Myers kernel

* `myersX8_run`: the Core IR function `myersX8` terminates without runtime
  error, and afterwards `res[l] = editDist (lane a m l) b` for every lane
  `l < 8`, for all inputs with `|a| = 8 m`, `m + |b| < 2^56` and workspaces of
  the documented sizes (arbitrary initial contents).
* `myersX8_C`: the same for the compiled MiniC function `lhpc_myers_x8`.
-/
import LeanHPC.Kernels.Myers.X8Setup
import LeanHPC.Compiler.FuncCorrect

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

/-- Arguments of `lhpc_myers_x8(a, m, b, |b|, peq, pv, mv, hv, res)`. -/
def myersX8Args (a : List (BitVec 8)) (m : Nat) (b : List (BitVec 8)) (PEQ PV MV HV RES : Buf) : List Arg :=
  [.array (DP.bytes a), .scalar (N64 m), .array (DP.bytes b), .scalar (N64 b.length),
   .array PEQ, .array PV, .array MV, .array HV, .array RES]

/-- `for l in 0..8: res[l] = x`. -/
theorem res_fill (x : String) (val : Nat) (st : State) (R : Buf) (hR : st.arrs "res" = some R)
    (hRe : R.elt = .u64) (hRs : 8 ≤ R.size) (hx : st.locals x = some (N64 val)) (hxl : x ≠ "l") :
    ∃ st', exec (.loop "l" (.lit (N64 0)) (8 : Expr) (DSL.st "res" (DSL.v "l") (DSL.v x))) st = some st' ∧
      (∃ R', st'.arrs "res" = some R' ∧ R'.elt = .u64 ∧ R'.size = R.size ∧ ∀ l < 8, R'.data l = some (N64 val)) ∧
      (∀ y, y ≠ "l" → st'.locals y = st.locals y) ∧ (∀ y, y ≠ "res" → st'.arrs y = st.arrs y) := by
  let FI := fun l (s : State) => (∃ R', s.arrs "res" = some R' ∧ R'.elt = .u64 ∧ R'.size = R.size ∧
      ∀ l' < l, R'.data l' = some (N64 val)) ∧
    (∀ y, y ≠ "l" → s.locals y = st.locals y) ∧ (∀ y, y ≠ "res" → s.arrs y = st.arrs y)
  obtain ⟨S, ⟨⟨R', hR', hRe', hRs', hRd⟩, hl, ha⟩, hx'⟩ := exec_for0 (Inv := FI) (n := 8) (st := st) (i := "l")
    (hi := (8 : Expr)) (body := DSL.st "res" (DSL.v "l") (DSL.v x)) (by decide) rfl
    (fun l s hl' h => by
      obtain ⟨⟨Rs, hRs1, hRs2, hRs3, hRs4⟩, hls, has⟩ := h
      refine ⟨(s.setLocal "l" (N64 l)).setArr "res" (Rs.write l (N64 val)),
        x_store (arr := "res") (B := Rs) (n := l) (w := N64 val) (by simp [hRs1])
          (x_var (show (s.setLocal "l" (N64 l)).locals "l" = some (N64 l) by simp))
          (x_var (show (s.setLocal "l" (N64 l)).locals x = some (N64 val) by simp [hxl, hls x hxl, hx]))
          (by omega) (by omega) (by simp [Val.ty, hRs2]), ⟨Rs.write l (N64 val), by simp, by simp [hRs2], by simp [hRs3],
        fun l' hl'' => ?_⟩, fun y hy => by simp [hy, hls y hy], fun y hy => by simp [hy, has y hy]⟩
      by_cases he : l' = l
      · subst he; simp
      · simp [he, hRs4 l' (by omega)])
    ⟨⟨R, hR, hRe, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨_, hx', ⟨R', by simpa using hR', hRe', hRs', hRd⟩, fun y hy => by simp [hy, hl y hy],
    fun y hy => by simp [ha y hy]⟩

theorem lane_zero (a : List (BitVec 8)) (l : Nat) : lane a 0 l = [] := by simp [lane]

/-- **Kernel correctness (IR level).** -/
theorem myersX8_run (a b : List (BitVec 8)) (m : Nat) (PEQ PV MV HV RES : Buf) (ha : a.length = 8 * m)
    (hb : m + b.length < 2 ^ 56)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64) (hHe : HV.elt = .u64) (hRe : RES.elt = .u64)
    (hPs : 2048 * nBlocks m ≤ PEQ.size) (hVs : 8 * nBlocks m ≤ PV.size) (hMs : 8 * nBlocks m ≤ MV.size)
    (hHs : 32 ≤ HV.size) (hRs : 8 ≤ RES.size) :
    ∃ st' R, myersX8.run (myersX8Args a m b PEQ PV MV HV RES) = some (N64 0, st') ∧ st'.arrs "res" = some R ∧
      8 ≤ R.size ∧ ∀ l < 8, R.data l = some (N64 (editDist (lane a m l) b)) := by
  obtain ⟨S0, hS0, hm0, hn0, ha0, hb0, hpeq0, hpv0, hmv0, hhv0, hres0⟩ : ∃ S0,
      initState myersX8.params (myersX8Args a m b PEQ PV MV HV RES) = some S0 ∧
      S0.locals "m" = some (N64 m) ∧ S0.locals "n" = some (N64 b.length) ∧
      S0.arrs "a" = some (DP.bytes a) ∧ S0.arrs "b" = some (DP.bytes b) ∧ S0.arrs "peq" = some PEQ ∧
      S0.arrs "pv" = some PV ∧ S0.arrs "mv" = some MV ∧ S0.arrs "hv" = some HV ∧ S0.arrs "res" = some RES := by
    simp [initState, myersX8, DSL.fn, DSL.arr, DSL.arrMut, DSL.scalar, myersX8Args, argOK, DP.bytes, Buf.ofList,
      hPe, hVe, hMe, hHe, hRe, Val.ty, List.lookup]
  have ebody : myersX8.body = .seq (.loop "l" (.lit (N64 0)) (8 : Expr) (DSL.st "res" (DSL.v "l") (DSL.v "n")))
      (.ite ((0 : Expr) <ᵤ DSL.v "m")
        (.seq ("nb" ::= ((DSL.v "m" - 1) >>> 6) + 1)
          (.seq ("lb" ::= (DSL.v "m" - 1) &&& 63)
            (.seq x8PeqStmt
              (.seq (.loop "k" (.lit (N64 0)) (DSL.v "nb" <<< 3) initBody)
                (.seq (.loop "l" (.lit (N64 0)) (8 : Expr) (DSL.st "res" (DSL.v "l") (DSL.v "m")))
                  (.loop "j" (.lit (N64 0)) (DSL.v "n") x8ColumnStmt))))))
        .skip) := rfl
  -- res[l] = n
  obtain ⟨S1, hx1, ⟨R1, hR1, hR1e, hR1s, hR1d⟩, hL1, hA1⟩ := res_fill "n" b.length S0 RES hres0 hRe hRs hn0 (by decide)
  have hm1 : S1.locals "m" = some (N64 m) := by rw [hL1 "m" (by decide)]; exact hm0
  rcases Nat.eq_zero_or_pos m with hz | hpos
  · -- no pattern positions: every distance is |b|
    subst hz
    refine ⟨S1, R1, ?_, hR1, by omega, fun l hl => by rw [hR1d l hl, lane_zero, editDist_nil_left]⟩
    simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, exec_seq_of hx1]
    rw [exec_ite_false (by have := ev_lt (st := S1) (ev_lit _ 0) (x_var hm1) (by omega) (by omega); simpa using this)]
    simp [myersX8, DSL.fn]
  -- the main path
  have hnbv : nBlocks m = (m - 1) / 64 + 1 := by simp only [nBlocks]; omega
  generalize hnbdef : (m - 1) / 64 + 1 = nb at hnbv
  have P : XParams a b m nb := ⟨hpos, ha, hnbdef.symm, hb⟩
  have hnbl := P.nb_lt
  let S2 := S1.setLocal "nb" (N64 nb)
  let S3 := S2.setLocal "lb" (N64 ((m - 1) % 64))
  have E2 : exec ("nb" ::= ((DSL.v "m" - 1) >>> 6) + 1) S1 = some S2 := by
    apply exec_assign_of
    have h := ev_add (ev_shr (ev_sub (x_var hm1) (ev_lit _ 1) (by omega) (by omega)) (s := 6) (by decide) (by omega))
      (ev_lit S1 1)
    rw [show (m - 1) / 2 ^ 6 + 1 = nb by omega] at h
    exact h
  have E3 : exec ("lb" ::= (DSL.v "m" - 1) &&& 63) S2 = some S3 := by
    apply exec_assign_of
    have h := ev_sub (st := S2) (x_var (show S2.locals "m" = some (N64 m) by simp [S2, hm1])) (ev_lit _ 1) (by omega) (show m < 2 ^ 64 by omega)
    simp only [DSL.and_def, DSL.sub_def, DSL.v_def, DSL.ofNat_def] at h ⊢
    simp only [eval_bin, h, eval_lit, Option.bind_some, evalBin, binBV, BinOp.isCmp,
      arithBV, Bool.false_eq_true, ite_false, Option.map_some]
    congr 2; apply BitVec.eq_of_toNat_eq
    rw [toNat_and63 _ (by omega)]; simp; omega
  -- match table
  obtain ⟨S4, hx4, ⟨PEQ', hP4, hP4s, hPOK⟩, hL4, hA4⟩ := x8peq_phase (sz := PEQ.size) ha hpos (by omega)
    hnbdef.symm (by omega) S3 (by simp [S3, S2, hm1]) (by simp [S3, S2]) (by simp [S3, S2, hA1 "a" (by decide), ha0])
    PEQ (by simp [S3, S2, hA1 "peq" (by decide), hpeq0]) hPe rfl
  -- pv / mv
  obtain ⟨S5, ⟨⟨PV', MV', hpv5, hmv5, hPVe', hMVe', hPVs', hMVs', hinit⟩, hL5, hA5⟩, hx5⟩ :=
    exec_for0 (Inv := IInv PV.size MV.size S4) (n := 8 * nb) (st := S4) (i := "k") (hi := DSL.v "nb" <<< 3)
      (body := initBody) (by omega)
      (by
        have h := ev_shl (st := S4) (x_var (show S4.locals "nb" = some (N64 nb) by
          rw [hL4 "nb" (by simp)]; simp [S3, S2])) (s := 3) (by decide)
        rw [show nb * 2 ^ 3 = 8 * nb by omega] at h
        exact h)
      (fun k s hk h => init_step PV.size MV.size S4 k (by omega) (by omega) (by omega) s h)
      ⟨⟨PV, MV, by rw [hA4 "pv" (by simp)]; simp [S3, S2, hA1 "pv" (by decide), hpv0],
        by rw [hA4 "mv" (by simp)]; simp [S3, S2, hA1 "mv" (by decide), hmv0], hVe, hMe, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let S5' := S5.setLocal "k" (N64 (8 * nb))
  have L5 : ∀ y, y ∉ ["t", "l", "lm", "i", "idx", "k"] → S5'.locals y = S3.locals y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [S5', State.setLocal_locals, hy.2.2.2.2.2, ite_false]
    rw [hL5 y hy.2.2.2.2.2, hL4 y (by simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1])]
  have A5 : ∀ y, y ≠ "peq" → y ≠ "pv" → y ≠ "mv" → S5'.arrs y = S1.arrs y := by
    intro y h1 h2 h3
    simp only [S5', State.setLocal_arrs]; rw [hA5 y h2 h3, hA4 y h1]; simp [S3, S2]
  -- res[l] = m
  obtain ⟨S6, hx6, ⟨R6, hR6, hR6e, hR6s, hR6d⟩, hL6, hA6⟩ := res_fill "m" m S5' R1
    (by rw [A5 "res" (by decide) (by decide) (by decide)]; exact hR1) hR1e (by omega)
    (by rw [L5 "m" (by simp)]; simp [S3, S2, hm1]) (by decide)
  -- the main loop
  have hC0 : XColInv a b m nb PEQ' 0 S6 := by
    have L6 : ∀ y, y ∉ ["t", "l", "lm", "i", "idx", "k"] → S6.locals y = S3.locals y := by
      intro y hy
      have : y ≠ "l" := by intro h; subst h; simp at hy
      rw [hL6 y this, L5 y hy]
    refine ⟨⟨by rw [L6 "m" (by simp)]; simp [S3, S2, hm1], by rw [L6 "nb" (by simp)]; simp [S3, S2],
      by rw [L6 "lb" (by simp)]; simp [S3],
      by rw [hA6 "a" (by decide), A5 "a" (by decide) (by decide) (by decide), hA1 "a" (by decide)]; exact ha0,
      by rw [hA6 "b" (by decide), A5 "b" (by decide) (by decide) (by decide), hA1 "b" (by decide)]; exact hb0,
      by rw [hA6 "peq" (by decide)]; simpa [S5', hA5 "peq" (by decide) (by decide)] using hP4⟩,
      PV', MV', HV, R6, by rw [hA6 "pv" (by decide)]; simpa [S5'] using hpv5,
      by rw [hA6 "mv" (by decide)]; simpa [S5'] using hmv5,
      by rw [hA6 "hv" (by decide), A5 "hv" (by decide) (by decide) (by decide), hA1 "hv" (by decide)]; exact hhv0,
      hR6, ⟨hPVe', hMVe', hHe, hR6e, by omega, by omega, hHs, by omega⟩, fun l hl kk hkk => ?_, fun l hl => ?_⟩
    · obtain ⟨h1, h2⟩ := hinit (8 * kk + l) (by omega)
      refine ⟨_, _, h1, h2, fun t ht hm => ?_⟩
      simp only [Nat.not_lt_zero, ite_false]
      rw [dv_zero (lane a m l) b _ hm]
      simp only [BitVec.getLsbD_not, ht, decide_true, Bool.true_and]
      simp
    · rw [hR6d l hl, dpMat_zero_right _ _ _ (by rw [lane_length ha hl]; exact Nat.le_refl m)]
  obtain ⟨S7, hC7, hx7⟩ := exec_for0 (Inv := XColInv a b m nb PEQ') (n := b.length) (st := S6) (i := "j")
    (hi := DSL.v "n") (body := x8ColumnStmt) (by omega)
    (x_var (by
      have : S6.locals "n" = S3.locals "n" := by rw [hL6 "n" (by decide), L5 "n" (by simp)]
      rw [this]; simp [S3, S2, hL1 "n" (by decide), hn0]))
    (fun j s hj h => x8Column_step P PEQ' hPOK j hj s h) hC0
  obtain ⟨-, PV7, MV7, HV7, R7, -, -, -, hR7, hB7, -, hR7d⟩ := hC7
  refine ⟨S7.setLocal "j" (N64 b.length), R7, ?_, by simpa using hR7, hB7.2.2.2.2.2.2.2, fun l hl => ?_⟩
  · simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, exec_seq_of hx1]
    rw [exec_ite_true (by have := ev_lt (st := S1) (ev_lit _ 0) (x_var hm1) (by omega) (by omega); simpa [hpos] using this),
      exec_seq_of E2, exec_seq_of E3, exec_seq_of hx4, exec_seq_of hx5,
      exec_seq_of hx6, hx7]
    simp [myersX8, DSL.fn]
  · have h1 := hR7d l hl
    simp only at h1
    rw [h1]
    have := dpMat_full (lane a m l) b
    rw [lane_length ha hl] at this
    rw [this]

theorem myersX8Args_WT (a : List (BitVec 8)) (m : Nat) (b : List (BitVec 8)) (PEQ PV MV HV RES : Buf)
    (h1 : (Arg.array PEQ).WT) (h2 : (Arg.array PV).WT) (h3 : (Arg.array MV).WT) (h4 : (Arg.array HV).WT)
    (h5 : (Arg.array RES).WT) : ∀ x ∈ myersX8Args a m b PEQ PV MV HV RES, x.WT := by
  have hbytes : ∀ s : List (BitVec 8), (Arg.array (DP.bytes s)).WT := by
    intro s i v _ hv
    simp only [DP.bytes, Buf.ofList, List.getElem?_map] at hv
    rcases hs : s[i]? with _ | x <;> simp [hs] at hv
    subst hv; simp [Val.ty, DP.bytes, Buf.ofList]
  intro x hx
  simp only [myersX8Args, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbytes a
  · trivial
  · exact hbytes b
  · trivial
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The verified compiler accepts the kernel (checked by kernel reduction). -/
theorem myersX8_compiles : (Compiler.compileFunc myersX8).isSome = true := by decide

/-- **Kernel correctness (C level).**  For the MiniC function `cf` produced by
the verified compiler (and printed by `lhpc` into `lhpc_myers.c`), a call
`lhpc_myers_x8(a, m, b, |b|, peq, pv, mv, hv, res)` with `|a| = 8 m`,
`m + |b| < 2^56` and well-typed `uint64_t` workspaces of at least `2048·nb`,
`8·nb`, `8·nb`, `32` and `8` cells (`nb = ⌈m/64⌉`, arbitrary initial contents)
terminates without undefined behaviour, returns 0, and leaves in `res[l]` the
edit distance of the lane pattern `a[l m .. l m + m)` and `b`, for every `l < 8`. -/
theorem myersX8_C (cf : C.CFunc) (hc : Compiler.compileFunc myersX8 = some cf)
    (a b : List (BitVec 8)) (m : Nat) (PEQ PV MV HV RES : Buf) (ha : a.length = 8 * m)
    (hb : m + b.length < 2 ^ 56)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64) (hHe : HV.elt = .u64) (hRe : RES.elt = .u64)
    (hPs : 2048 * nBlocks m ≤ PEQ.size) (hVs : 8 * nBlocks m ≤ PV.size) (hMs : 8 * nBlocks m ≤ MV.size)
    (hHs : 32 ≤ HV.size) (hRs : 8 ≤ RES.size)
    (w1 : (Arg.array PEQ).WT) (w2 : (Arg.array PV).WT) (w3 : (Arg.array MV).WT) (w4 : (Arg.array HV).WT)
    (w5 : (Arg.array RES).WT) :
    ∃ mem', cf.Run (Compiler.argsC (myersX8Args a m b PEQ PV MV HV RES))
        (Compiler.memC (myersX8Args a m b PEQ PV MV HV RES)) (.ulong, 0) mem' ∧
      ∃ cb, mem' 8 = some cb ∧ ∀ l < 8, cb.data l = some (editDist (lane a m l) b : Int) := by
  obtain ⟨st', R, hrun, hR, hRsz, hRd⟩ := myersX8_run a b m PEQ PV MV HV RES ha hb hPe hVe hMe hHe hRe hPs hVs hMs hHs hRs
  obtain ⟨mem', hRun, harr⟩ :=
    Compiler.compileFunc_correct myersX8 cf hc _ (myersX8Args_WT a m b PEQ PV MV HV RES w1 w2 w3 w4 w5) _ _ hrun
  obtain ⟨cb, hcb, hcbs, hcbd⟩ := harr "res" .u64 true R rfl hR
  refine ⟨mem', by simpa [Val.toNat, Compiler.tyC, Compiler.cty, myersX8, DSL.fn] using hRun, cb, hcb, fun l hl => ?_⟩
  rw [hcbd l (by omega), hRd l hl]
  have hd := editDist_le_add (lane a m l) b
  have hlen := lane_length ha hl
  simp [Val.toNat, Nat.mod_eq_of_lt (show editDist (lane a m l) b < 2 ^ 64 by omega)]

end LeanHPC.Kernels.Myers
