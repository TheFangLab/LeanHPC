/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the path kernel

* `myersPath_run`: the Core IR function `myersPath` terminates without runtime
  error and returns `p` such that `ops[p .. m+n)` encodes an edit script that
  aligns `a` with `b` and has minimum cost `editDist a b`.
* `myersPath_C`: the same for the compiled MiniC function `lhpc_myers_path`.
-/
import LeanHPC.Kernels.Myers.PathTrace
import LeanHPC.Kernels.Myers.Proof
import LeanHPC.IR.Frame

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

/-- Arguments of `lhpc_myers_path(a, |a|, b, |b|, peq, pv, mv, vh, hh, ops)`. -/
def myersPathArgs (a b : List (BitVec 8)) (PEQ PV MV VH HH OPS : Buf) : List Arg :=
  [.array (DP.bytes a), .scalar (N64 a.length), .array (DP.bytes b), .scalar (N64 b.length),
   .array PEQ, .array PV, .array MV, .array VH, .array HH, .array OPS]

/-- **Kernel correctness (IR level).** -/
theorem myersPath_run (a b : List (BitVec 8)) (PEQ PV MV VH HH OPS : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hmem : nBlocks a.length * b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64) (hVHe : VH.elt = .u64)
    (hHHe : HH.elt = .u64) (hOe : OPS.elt = .u8)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size) (hMs : nBlocks a.length ≤ MV.size)
    (hVHs : nBlocks a.length * b.length ≤ VH.size) (hHHs : nBlocks a.length * b.length ≤ HH.size)
    (hOs : a.length + b.length ≤ OPS.size) :
    ∃ (st' : State) (p : Nat) (ops : List Op) (R : Buf), myersPath.run (myersPathArgs a b PEQ PV MV VH HH OPS) = some (N64 p, st') ∧
      st'.arrs "ops" = some R ∧ a.length + b.length ≤ R.size ∧ p ≤ a.length + b.length ∧ ops.length = a.length + b.length - p ∧
      Aligns ops a b ∧ cost ops = editDist a b ∧
      ∀ q (hq : q < ops.length), R.data (p + q) = some (.u8 (BitVec.ofNat 8 (opByte ops[q]))) := by
  obtain ⟨S0, hS0, hm0, hn0, ha0, hb0, hpeq0, hpv0, hmv0, hvh0, hhh0, hops0⟩ : ∃ S0,
      initState myersPath.params (myersPathArgs a b PEQ PV MV VH HH OPS) = some S0 ∧
      S0.locals "m" = some (N64 a.length) ∧ S0.locals "n" = some (N64 b.length) ∧
      S0.arrs "a" = some (DP.bytes a) ∧ S0.arrs "b" = some (DP.bytes b) ∧ S0.arrs "peq" = some PEQ ∧
      S0.arrs "pv" = some PV ∧ S0.arrs "mv" = some MV ∧ S0.arrs "vh" = some VH ∧ S0.arrs "hh" = some HH ∧
      S0.arrs "ops" = some OPS := by
    simp [initState, myersPath, DSL.fn, DSL.arr, DSL.arrMut, DSL.scalar, myersPathArgs, argOK, DP.bytes,
      Buf.ofList, hPe, hVe, hMe, hVHe, hHHe, hOe, Val.ty, List.lookup]
  have ebody : myersPath.body = .seq ("p" ::= DSL.v "m" + DSL.v "n") (.seq ("nb" ::= (0 : Expr))
      (.seq (.ite (.bin .lt (.lit (.u64 (BitVec.ofNat 64 0))) (.var "m"))
        (.seq ("nb" ::= .bin .add (.bin .shr (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
              (.lit (.u64 (BitVec.ofNat 64 6)))) (.lit (.u64 (BitVec.ofNat 64 1))))
          (.seq ("last" ::= .bin .sub (.var "nb") (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq ("lb" ::= .bin .band (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
                (.lit (.u64 (BitVec.ofNat 64 63))))
              (.seq peqStmt
                (.seq (.loop "k" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "nb") initBody)
                  (.seq ("score" ::= .var "m")
                    (.loop "j" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "n") pathColumnStmt)))))))
        .skip)
      (.seq ("i" ::= DSL.v "m") (.seq ("j" ::= DSL.v "n")
        (.seq ("len" ::= (DSL.v "i" + DSL.v "j" + 1) >>> (1 : Expr))
        (.seq (.loop "s" (.lit (N64 0)) (DSL.v "len") tbStmt)
        (.seq ("len" ::= DSL.v "i" + DSL.v "j")
        (.loop "s" (.lit (N64 0)) (DSL.v "len") (DSL.when (0 <ᵤ DSL.v "i" + DSL.v "j") tbStmt))))))))) := rfl
  have hm64 : a.length % 18446744073709551616 = a.length := Nat.mod_eq_of_lt (by omega)
  let S1' := S0.setLocal "p" (N64 (a.length + b.length))
  let S1 := S1'.setLocal "nb" (N64 0)
  have E0 : exec ("p" ::= DSL.v "m" + DSL.v "n") S0 = some S1' := exec_assign_of (ev_add (x_var hm0) (x_var hn0))
  have E0b : exec ("nb" ::= (0 : Expr)) S1' = some S1 := exec_assign_of (ev_lit _ 0)
  -- the forward pass: a state with the history, or nothing when `m = 0`
  obtain ⟨nb, VHf, HHf, S2, hx2, hnbm, hH2⟩ : ∃ nb VHf HHf S2,
      exec (.ite (.bin .lt (.lit (.u64 (BitVec.ofNat 64 0))) (.var "m"))
        (.seq ("nb" ::= .bin .add (.bin .shr (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
              (.lit (.u64 (BitVec.ofNat 64 6)))) (.lit (.u64 (BitVec.ofNat 64 1))))
          (.seq ("last" ::= .bin .sub (.var "nb") (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq ("lb" ::= .bin .band (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
                (.lit (.u64 (BitVec.ofNat 64 63))))
              (.seq peqStmt
                (.seq (.loop "k" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "nb") initBody)
                  (.seq ("score" ::= .var "m")
                    (.loop "j" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "n") pathColumnStmt)))))))
        .skip) S1 = some S2 ∧ nb * b.length < 2 ^ 60 ∧
      (0 < a.length → S2.locals "nb" = some (N64 nb) ∧ S2.arrs "vh" = some VHf ∧ S2.arrs "hh" = some HHf ∧
        HistOK a b nb b.length 0 VHf HHf ∧ nb = (a.length - 1) / 64 + 1) := by
    rcases Nat.eq_zero_or_pos a.length with hz | hpos
    · refine ⟨0, VH, HH, S1, ?_, by simp, fun h => absurd h (by omega)⟩
      rw [exec_ite_false (by simp [S1, S1', hm0, evalBin, binBV, BinOp.isCmp, cmpBV, hz])]
      rfl
    have hnbv : nBlocks a.length = (a.length - 1) / 64 + 1 := by simp only [nBlocks]; omega
    generalize hnbdef : (a.length - 1) / 64 + 1 = nb at hnbv
    have P : Params a b nb := ⟨hpos, hnbdef.symm, hb⟩
    have hnb := P.nb_lt
    have hnb0 := P.nb_pos
    rw [hnbv] at hmem hPs hVs hMs hVHs hHHs
    let T2 := S1.setLocal "nb" (.u64 (BitVec.ofNat 64 nb))
    let T3 := T2.setLocal "last" (.u64 (BitVec.ofNat 64 (nb - 1)))
    let T4 := T3.setLocal "lb" (.u64 (BitVec.ofNat 64 ((a.length - 1) % 64)))
    have hm1 : S1.locals "m" = some (N64 a.length) := by simp [S1, S1', hm0]
    have E1 : exec ("nb" ::= .bin .add (.bin .shr (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
        (.lit (.u64 (BitVec.ofNat 64 6)))) (.lit (.u64 (BitVec.ofNat 64 1)))) S1 = some T2 := by
      apply exec_assign_of
      simp only [eval_bin, eval_var, eval_lit, hm1, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
        Bool.false_eq_true, Option.map_some, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT,
        ite_true, ite_false]
      rw [nb_val _ hpos (by omega), hnbdef]
    have E2 : exec ("last" ::= .bin .sub (.var "nb") (.lit (.u64 (BitVec.ofNat 64 1)))) T2 = some T3 := by
      apply exec_assign_of
      simp only [T2, eval_bin, eval_var, eval_lit, State.setLocal_locals, ite_true, Option.bind_some, evalBin,
        binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, ite_false, Option.map_some]
      congr 2; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have E3 : exec ("lb" ::= .bin .band (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
        (.lit (.u64 (BitVec.ofNat 64 63)))) T3 = some T4 := by
      apply exec_assign_of
      simp only [T3, T2, eval_bin, eval_var, eval_lit, State.setLocal_locals, String.reduceEq, ite_false, hm1,
        Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, Option.map_some]
      rw [lb_val _ hpos (by omega)]
    obtain ⟨T5, hx5, ⟨PEQ', hP5, hP5s, hPOK⟩, hL5, hA5⟩ := peq_phase a nb PEQ.size (by omega) hnb
      (by rw [← hnbdef]; omega) (by omega) T4
      ⟨by simp [T4, T3, T2, hm1], by simp [T4, T3, T2], by simp [T4, T3, T2, S1, S1', ha0]⟩ PEQ
      (by simp [T4, T3, T2, S1, S1', hpeq0]) hPe rfl
    obtain ⟨T6, ⟨⟨PV', MV', hpv6, hmv6, hPVe', hMVe', hPVs', hMVs', hinit⟩, hL6, hA6⟩, hx6⟩ :=
      exec_for0 (Inv := IInv PV.size MV.size T5) (n := nb) (st := T5) (i := "k") (hi := .var "nb")
        (body := initBody) (by omega)
        (by show T5.locals "nb" = _; rw [hL5 "nb" (by simp)]; simp [T4, T3, T2])
        (fun k s hk h => init_step PV.size MV.size T5 k (by omega) (by omega) (by omega) s h)
        ⟨⟨PV, MV, by rw [hA5 "pv" (by simp)]; simp [T4, T3, T2, S1, S1', hpv0],
          by rw [hA5 "mv" (by simp)]; simp [T4, T3, T2, S1, S1', hmv0], hVe, hMe, rfl, rfl,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
    let T6' := T6.setLocal "k" (.u64 (BitVec.ofNat 64 nb))
    let T7 := T6'.setLocal "score" (.u64 (BitVec.ofNat 64 a.length))
    have L7 : ∀ y, y ∉ ["t", "i", "idx", "k", "score"] → T7.locals y = T4.locals y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [T7, T6', State.setLocal_locals, hy.2.2.2.2, hy.2.2.2.1, ite_false]
      rw [hL6 y hy.2.2.2.1, hL5 y (by simp [hy.1, hy.2.1, hy.2.2.1])]
    have A7 : ∀ y, y ≠ "peq" → y ≠ "pv" → y ≠ "mv" → T7.arrs y = S1.arrs y := by
      intro y h1 h2 h3
      simp only [T7, T6', State.setLocal_arrs]; rw [hA6 y h2 h3, hA5 y h1]; simp [T4, T3, T2]
    have E7 : exec ("score" ::= .var "m") T6' = some T7 := by
      apply exec_assign_of
      have := hL6 "m" (by simp); have h5 := hL5 "m" (by simp)
      simp only [T6', eval_var, State.setLocal_locals, String.reduceEq, ite_false, this, h5]
      simp [T4, T3, T2, hm1]
    have hC0 : PColInv a b nb PEQ' 0 T7 := by
      refine ⟨⟨⟨by rw [L7 "nb" (by simp)]; simp [T4, T3, T2], by rw [L7 "last" (by simp)]; simp [T4, T3],
        by rw [L7 "lb" (by simp)]; simp [T4], by rw [A7 "a" (by simp) (by simp) (by simp)]; simp [S1, S1', ha0],
        by rw [A7 "b" (by simp) (by simp) (by simp)]; simp [S1, S1', hb0],
        by simp only [T7, T6', State.setLocal_arrs]; rw [hA6 "peq" (by simp) (by simp)]; exact hP5⟩,
        by simp [T7, dpMat_zero_right a b a.length (Nat.le_refl _)], PV', MV', by simpa [T7, T6'] using hpv6,
        by simpa [T7, T6'] using hmv6, hPVe', hMVe', by omega, by omega, fun kk hkk => ?_⟩,
        VH, HH, by rw [A7 "vh" (by simp) (by simp) (by simp)]; simp [S1, S1', hvh0],
        by rw [A7 "hh" (by simp) (by simp) (by simp)]; simp [S1, S1', hhh0],
        hVHe, hHHe, hVHs, hHHs, fun jj kk h _ => absurd h (by omega)⟩
      obtain ⟨h1, h2⟩ := hinit kk hkk
      refine ⟨_, _, h1, h2, fun t ht hm => ?_⟩
      simp only [Nat.not_lt_zero, ite_false]
      rw [dv_zero a b _ hm]
      simp only [BitVec.getLsbD_not, ht, decide_true, Bool.true_and]
      simp
    obtain ⟨T8, hC8, hx8⟩ := exec_for0 (Inv := PColInv a b nb PEQ') (n := b.length) (st := T7) (i := "j")
      (hi := .var "n") (body := pathColumnStmt) (by omega)
      (by show T7.locals "n" = _; rw [L7 "n" (by simp)]; simp [T4, T3, T2, S1, S1', hn0])
      (fun j s hj h => pathColumn_step a b nb P hmem PEQ' hPOK j hj s h) hC0
    obtain ⟨⟨hF8, -, -⟩, VHf, HHf, hvh8, hhh8, hH8⟩ := hC8
    refine ⟨nb, VHf, HHf, T8.setLocal "j" (N64 b.length), ?_, hmem, fun _ => ⟨?_, by simpa using hvh8,
      by simpa using hhh8, hH8, rfl⟩⟩
    · rw [exec_ite_true (by simp [S1, S1', hm0, evalBin, binBV, BinOp.isCmp, cmpBV, BitVec.ult, hm64, hpos]),
        exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of hx5, exec_seq_of hx6, exec_seq_of E7, hx8]
    · simp; exact hF8.1
  -- frame of the forward pass
  have hL2 : ∀ y ∈ ["m", "n"], S2.locals y = S1.locals y := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact exec_locals_frame _ _ _ _ (by rfl) hx2
  have hA2 : ∀ y ∈ ["a", "b", "ops"], S2.arrs y = S1.arrs y := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> exact exec_arrs_frame _ _ _ _ (by rfl) hx2
  have hp2 : S2.locals "p" = S1.locals "p" := exec_locals_frame _ _ _ _ (by rfl) hx2
  have hm2 : S2.locals "m" = some (N64 a.length) := by rw [hL2 "m" (by simp)]; simp [S1, S1', hm0]
  have hn2 : S2.locals "n" = some (N64 b.length) := by rw [hL2 "n" (by simp)]; simp [S1, S1', hn0]
  -- the traceback
  let S3 := S2.setLocal "i" (N64 a.length)
  let S4 := S3.setLocal "j" (N64 b.length)
  have E3 : exec ("i" ::= DSL.v "m") S2 = some S3 := exec_assign_of (x_var hm2)
  have E4 : exec ("j" ::= DSL.v "n") S3 = some S4 := exec_assign_of (x_var (by simp [S3, hn2]))
  have hT0 : TInv a b nb VHf HHf (fun y => y = a.length + b.length) S4 := by
    have ha4 : S4.arrs "a" = some (DP.bytes a) := by
      rw [show S4.arrs "a" = S2.arrs "a" from rfl, hA2 "a" (by simp)]; simp [S1, S1', ha0]
    have hb4 : S4.arrs "b" = some (DP.bytes b) := by
      rw [show S4.arrs "b" = S2.arrs "b" from rfl, hA2 "b" (by simp)]; simp [S1, S1', hb0]
    have ho4 : S4.arrs "ops" = some OPS := by
      rw [show S4.arrs "ops" = S2.arrs "ops" from rfl, hA2 "ops" (by simp)]; simp [S1, S1', hops0]
    have hp4 : S4.locals "p" = some (N64 (a.length + b.length)) := by simp [S4, S3, hp2, S1, S1']
    refine ⟨by simp [S4, S3, hm2], by simp [S4, S3, hn2], ha4, hb4, ?_, a.length, b.length,
      a.length + b.length, [], OPS, by simp [S4, S3], by simp [S4], hp4, ho4, hOe, hOs, Nat.le_refl _,
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, by simp, fun q hq => absurd hq (by simp), ?_, ?_⟩
    · intro h0
      obtain ⟨h1, h2, h3, h4, h5⟩ := hH2 h0
      exact ⟨by simp [S4, S3, h1], h2, h3, h4, h5⟩
    · simp only [List.drop_length]; exact .nil
    · simp [cost, dpMat_full]
  -- first traceback loop: ⌈(m+n)/2⌉ steps, all active
  let L1 := (a.length + b.length + 1) / 2
  let S5 := S4.setLocal "len" (N64 L1)
  have E5 : exec ("len" ::= (DSL.v "i" + DSL.v "j" + 1) >>> (1 : Expr)) S4 = some S5 := by
    apply exec_assign_of
    have h := ev_shr (ev_add (ev_add (x_var (show S4.locals "i" = some (N64 a.length) by simp [S4, S3]))
      (x_var (show S4.locals "j" = some (N64 b.length) by simp [S4]))) (ev_lit _ 1)) (s := 1) (by decide)
      (by omega)
    exact h
  have hT5 : TInv a b nb VHf HHf (fun y => a.length + b.length ≤ y + 2 * 0 ∧ y + 0 ≤ a.length + b.length) S5 :=
    (hT0.setLocal _ (by simp)).mono fun y hy => by subst hy; omega
  obtain ⟨S6, hT6, hx6⟩ := exec_for0
    (Inv := fun t st => TInv a b nb VHf HHf (fun y => a.length + b.length ≤ y + 2 * t ∧ y + t ≤ a.length + b.length) st)
    (n := L1) (st := S5) (i := "s") (hi := DSL.v "len") (body := tbStmt) (by omega) (x_var (by simp [S5]))
    (fun t st ht h => by
      obtain ⟨i, j, hi, hj, hij, h0⟩ := (TInv.setLocal (N64 t) (x := "s") (by simp) h).pin
      obtain ⟨st', hx, h'⟩ := tb_active a b nb VHf HHf hb hnbm _ (fun x hx => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := hx; omega) _ h0
      exact ⟨st', hx, h'.mono fun y hy => by
        obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hy; constructor <;> omega⟩) hT5
  have hx6' : exec (.loop "s" (.lit (N64 0)) (DSL.v "len") tbStmt) S5 = some (S6.setLocal "s" (N64 L1)) := hx6
  -- second traceback loop: the remaining steps, guarded
  obtain ⟨i1, j1, hi1, hj1, hij1, hT6'⟩ := (TInv.setLocal (N64 L1) (x := "s") (by simp) hT6).pin
  let S7 := (S6.setLocal "s" (N64 L1)).setLocal "len" (N64 (i1 + j1))
  have E7 : exec ("len" ::= DSL.v "i" + DSL.v "j") (S6.setLocal "s" (N64 L1)) = some S7 :=
    exec_assign_of (ev_add (x_var hi1) (x_var hj1))
  have hT7 : TInv a b nb VHf HHf (fun y => y + 0 ≤ i1 + j1) S7 :=
    (hT6'.setLocal _ (by simp)).mono fun y hy => by obtain ⟨-, h2⟩ := hy; omega
  obtain ⟨S8, hT8, hx8⟩ := exec_for0 (Inv := fun s st => TInv a b nb VHf HHf (fun y => y + s ≤ i1 + j1) st)
    (n := i1 + j1) (st := S7) (i := "s") (hi := DSL.v "len") (body := DSL.when (0 <ᵤ DSL.v "i" + DSL.v "j") tbStmt)
    (by omega) (x_var (by simp [S7]))
    (fun s st hs h => tb_guard a b nb VHf HHf hb hnbm (i1 + j1) s hs st h) hT7
  obtain ⟨-, -, -, -, -, i, j, p, ops, R, hi8, hj8, hp8, hops8, -, hRs, -, -, hip, hpm, hs8, hlen, hdata, hal,
    hcost⟩ := hT8
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst hi0 hj0
  refine ⟨S8.setLocal "s" (N64 (i1 + j1)), p, ops, R, ?_, by simpa using hops8, hRs, hpm, hlen,
    by simpa using hal, ?_, hdata⟩
  · simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, exec_seq_of E0, exec_seq_of E0b,
      exec_seq_of hx2, exec_seq_of E3, exec_seq_of E4, exec_seq_of E5, exec_seq_of hx6', exec_seq_of E7, hx8]
    simp [myersPath, DSL.fn, hp8]
  · have : dpMat a b 0 0 = 0 := dpMat_zero_left a b 0 (Nat.zero_le _)
    omega

theorem myersPathArgs_WT (a b : List (BitVec 8)) (PEQ PV MV VH HH OPS : Buf)
    (h1 : (Arg.array PEQ).WT) (h2 : (Arg.array PV).WT) (h3 : (Arg.array MV).WT) (h4 : (Arg.array VH).WT)
    (h5 : (Arg.array HH).WT) (h6 : (Arg.array OPS).WT) : ∀ x ∈ myersPathArgs a b PEQ PV MV VH HH OPS, x.WT := by
  have hbytes : ∀ s : List (BitVec 8), (Arg.array (DP.bytes s)).WT := by
    intro s i v _ hv
    simp only [DP.bytes, Buf.ofList, List.getElem?_map] at hv
    rcases hs : s[i]? with _ | x <;> simp [hs] at hv
    subst hv; simp [Val.ty, DP.bytes, Buf.ofList]
  intro x hx
  simp only [myersPathArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbytes a
  · trivial
  · exact hbytes b
  · trivial
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The verified compiler accepts the kernel (checked by kernel reduction). -/
theorem myersPath_compiles : (Compiler.compileFunc myersPath).isSome = true := by decide

/-- **Kernel correctness (C level).**  For the MiniC function `cf` produced by
the verified compiler (and printed by `lhpc` into `lhpc_myers.c`), a call
`lhpc_myers_path(a, m, b, n, peq, pv, mv, vh, hh, ops)` with `m + n < 2^60`,
`nb n < 2^60` (`nb = ⌈m/64⌉`) and well-typed workspaces of at least `256 nb`,
`nb`, `nb`, `nb n`, `nb n` (`uint64_t`) and `m + n` (`uint8_t`) cells, with
arbitrary initial contents, terminates without undefined behaviour and returns
`p` such that `ops[p .. m+n)` is an edit script (one byte per operation:
`'='`, `'X'`, `'D'`, `'I'`) that transforms `a` into `b` and whose cost is the
edit distance of `a` and `b`. -/
theorem myersPath_C (cf : C.CFunc) (hc : Compiler.compileFunc myersPath = some cf)
    (a b : List (BitVec 8)) (PEQ PV MV VH HH OPS : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hmem : nBlocks a.length * b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64) (hVHe : VH.elt = .u64)
    (hHHe : HH.elt = .u64) (hOe : OPS.elt = .u8)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size) (hMs : nBlocks a.length ≤ MV.size)
    (hVHs : nBlocks a.length * b.length ≤ VH.size) (hHHs : nBlocks a.length * b.length ≤ HH.size)
    (hOs : a.length + b.length ≤ OPS.size)
    (w1 : (Arg.array PEQ).WT) (w2 : (Arg.array PV).WT) (w3 : (Arg.array MV).WT) (w4 : (Arg.array VH).WT)
    (w5 : (Arg.array HH).WT) (w6 : (Arg.array OPS).WT) :
    ∃ (p : Nat) (ops : List Op) (mem' : C.CMem), cf.Run (Compiler.argsC (myersPathArgs a b PEQ PV MV VH HH OPS))
        (Compiler.memC (myersPathArgs a b PEQ PV MV VH HH OPS)) (.ulong, p) mem' ∧
      p ≤ a.length + b.length ∧ ops.length = a.length + b.length - p ∧
      Aligns ops a b ∧ cost ops = editDist a b ∧
      ∃ cb, mem' 9 = some cb ∧ ∀ q (hq : q < ops.length), cb.data (p + q) = some (opByte ops[q] : Int) := by
  obtain ⟨st', p, ops, R, hrun, hR, hRs, hpm, hlen, hal, hcost, hdata⟩ :=
    myersPath_run a b PEQ PV MV VH HH OPS hb hmem hPe hVe hMe hVHe hHHe hOe hPs hVs hMs hVHs hHHs hOs
  obtain ⟨mem', hRun, harr⟩ :=
    Compiler.compileFunc_correct myersPath cf hc _ (myersPathArgs_WT a b PEQ PV MV VH HH OPS w1 w2 w3 w4 w5 w6)
      _ _ hrun
  obtain ⟨cb, hcb, hcbs, hcbd⟩ := harr "ops" .u8 true R rfl hR
  refine ⟨p, ops, mem', ?_, hpm, hlen, hal, hcost, cb, hcb, fun q hq => ?_⟩
  · simpa [Val.toNat, Compiler.tyC, Compiler.cty, myersPath, DSL.fn, Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)]
      using hRun
  · rw [hcbd (p + q) (by omega), hdata q hq]
    have hc : opByte ops[q] < 256 := by cases ops[q] <;> simp [opByte]
    simp [Val.toNat, Nat.mod_eq_of_lt hc]

end LeanHPC.Kernels.Myers
