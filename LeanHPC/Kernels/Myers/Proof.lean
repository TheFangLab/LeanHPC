/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the Myers kernel

* `myers_run`: the Core IR function `myers` terminates without runtime error and
  returns `editDist a b`, for all byte strings with `|a| + |b| < 2^60` and
  workspaces of the documented sizes (arbitrary initial contents).
* `myers_C`: the same for the compiled MiniC function, i.e. the C code
  `lhpc_myers` emitted by `lhpc`.
-/
import LeanHPC.Kernels.Myers.Setup
import LeanHPC.Compiler.FuncCorrect

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec

theorem peq_phase (a : List (BitVec 8)) (nb sz : Nat) (hsz : 256 * nb ≤ sz) (hnb : 256 * nb < 2 ^ 63)
    (hnbm : a.length ≤ 64 * nb) (hm : a.length < 2 ^ 60) (st : State) (hS : SFrame a nb st) (P0 : Buf)
    (hP0 : st.arrs "peq" = some P0) (hP0e : P0.elt = .u64) (hP0s : P0.size = sz) :
    ∃ st', exec peqStmt st = some st' ∧ (∃ P, st'.arrs "peq" = some P ∧ P.size = sz ∧ PeqOK a nb P) ∧
      (∀ y, y ∉ ["t", "i", "idx"] → st'.locals y = st.locals y) ∧ (∀ y, y ≠ "peq" → st'.arrs y = st.arrs y) := by
  have e : peqStmt = .seq (.loop "t" (.lit (.u64 (BitVec.ofNat 64 0)))
      (.bin .mul (.var "nb") (.lit (.u64 (BitVec.ofNat 64 256)))) (.store "peq" (.var "t") (.lit (.u64 (BitVec.ofNat 64 0)))))
      (.loop "i" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "m") fillBody) := rfl
  obtain ⟨hSm, hSnb, hSa⟩ := hS
  -- zeroing loop
  let ZI := fun t (s : State) => ZInv sz t s ∧ (∀ y, y ≠ "t" → s.locals y = st.locals y) ∧
    (∀ y, y ≠ "peq" → s.arrs y = st.arrs y)
  obtain ⟨S1, ⟨hZ, hL1, hA1⟩, hx1⟩ := exec_for0 (Inv := ZI) (n := nb * 256) (st := st) (i := "t")
    (hi := .bin .mul (.var "nb") (.lit (.u64 (BitVec.ofNat 64 256))))
    (body := .store "peq" (.var "t") (.lit (.u64 (BitVec.ofNat 64 0)))) (by omega)
    (by simp [hSnb, evalBin, binBV, BinOp.isCmp, arithBV, ofNat_mul64])
    (fun t s ht hI => by
      obtain ⟨hz, hl, ha⟩ := hI
      obtain ⟨s', hx, hz', hl', ha'⟩ := zero_step sz t (by omega) (by omega) s hz
      refine ⟨s', hx, hz', fun y hy => ?_, fun y hy => by rw [ha' y hy, ha y hy]⟩
      rw [hl' y]; simp [hy, hl y hy])
    ⟨⟨P0, hP0, hP0e, hP0s, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  -- filling loop
  let S1' := S1.setLocal "t" (.u64 (BitVec.ofNat 64 (nb * 256)))
  let FI := fun i (s : State) => FInv a nb sz i s ∧ (∀ y, y ∉ ["t", "i", "idx"] → s.locals y = st.locals y) ∧
    (∀ y, y ≠ "peq" → s.arrs y = st.arrs y)
  have hF0 : FI 0 S1' := by
    obtain ⟨P, hP, hPe, hPs, hPd⟩ := hZ
    refine ⟨⟨P, by simpa [S1'] using hP, hPe, hPs, fun c hc k hk => ⟨0, hPd _ (by have := idx_lt hc hk; omega), ?_⟩⟩,
      fun y hy => ?_, fun y hy => by simpa [S1'] using hA1 y hy⟩
    · intro t _; simp
    · have : y ≠ "t" := by intro h; subst h; simp at hy
      simp [S1', this, hL1 y this]
  obtain ⟨S2, ⟨hFm, hL2, hA2⟩, hx2⟩ := exec_for0 (Inv := FI) (n := a.length) (st := S1') (i := "i")
    (hi := .var "m") (body := fillBody) (by omega)
    (by simp [S1', hL1 "m" (by decide), hSm])
    (fun i s hi hI => by
      obtain ⟨hf, hl, ha⟩ := hI
      have hS' : SFrame a nb s := ⟨by rw [hl "m" (by simp)]; exact hSm, by rw [hl "nb" (by simp)]; exact hSnb,
        by rw [ha "a" (by simp)]; exact hSa⟩
      obtain ⟨s', hx, hf', hl', ha'⟩ := fill_step a nb sz hsz hnb hnbm hm i hi s hS' hf
      refine ⟨s', hx, hf', fun y hy => ?_, fun y hy => by rw [ha' y hy, ha y hy]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [hl' y hy.2.1 hy.2.2, hl y (by simp [hy.1, hy.2.1, hy.2.2])])
    hF0
  refine ⟨S2.setLocal "i" (.u64 (BitVec.ofNat 64 a.length)), by rw [e, exec_seq_of hx1, hx2], ?_, ?_, ?_⟩
  · obtain ⟨P, hP, hPe, hPs, hPd⟩ := hFm
    refine ⟨P, by simpa using hP, hPs, hPe, by omega, fun c hc k hk => ?_⟩
    obtain ⟨x, hx, hb⟩ := hPd c hc k hk
    refine ⟨x, hx, fun t ht hmt => ?_⟩
    rw [hb t ht]; simp [hmt]
  · intro y hy
    have : y ≠ "i" := by intro h; subst h; simp at hy
    simp [this, hL2 y hy]
  · intro y hy; simp [hA2 y hy]

/-- The pv/mv initialisation loop body. -/
def initBody : Stmt :=
  .seq (.store "pv" (.var "k") (.un .bnot (.lit (.u64 (BitVec.ofNat 64 0)))))
    (.store "mv" (.var "k") (.lit (.u64 (BitVec.ofNat 64 0))))

/-- Invariant of the initialisation loop. -/
def IInv (szp szm : Nat) (st : State) (k : Nat) (s : State) : Prop :=
  (∃ PV MV : Buf, s.arrs "pv" = some PV ∧ s.arrs "mv" = some MV ∧ PV.elt = .u64 ∧ MV.elt = .u64 ∧
    PV.size = szp ∧ MV.size = szm ∧
    ∀ kk < k, PV.data kk = some (.u64 (~~~(BitVec.ofNat 64 0))) ∧ MV.data kk = some (.u64 (BitVec.ofNat 64 0))) ∧
  (∀ y, y ≠ "k" → s.locals y = st.locals y) ∧ (∀ y, y ≠ "pv" → y ≠ "mv" → s.arrs y = st.arrs y)

theorem init_step (szp szm : Nat) (st : State) (k : Nat) (hk : k < szp) (hk' : k < szm) (hk64 : k < 2 ^ 64)
    (s : State) (h : IInv szp szm st k s) :
    ∃ s', exec initBody (s.setLocal "k" (.u64 (BitVec.ofNat 64 k))) = some s' ∧ IInv szp szm st (k + 1) s' := by
  obtain ⟨⟨PV, MV, hpv, hmv, hPe, hMe, hPs, hMs, hd⟩, hl, ha⟩ := h
  have ek : (BitVec.ofNat 64 k).toNat = k := by simp [Nat.mod_eq_of_lt hk64]
  have E1 := exec_store_of (st := s.setLocal "k" (.u64 (BitVec.ofNat 64 k))) (a := "pv") (i := .var "k")
    (e := .un .bnot (.lit (.u64 (BitVec.ofNat 64 0)))) (buf := PV) (iv := BitVec.ofNat 64 k)
    (v := .u64 (~~~(BitVec.ofNat 64 0))) (by simp [hpv]) (by simp) (by simp [evalUn]) (by rw [ek]; omega)
    (by simp [Val.ty, hPe])
  have E2 := exec_store_of (st := (s.setLocal "k" (.u64 (BitVec.ofNat 64 k))).setArr "pv"
      (PV.write (BitVec.ofNat 64 k).toNat (.u64 (~~~(BitVec.ofNat 64 0))))) (a := "mv") (i := .var "k")
    (e := .lit (.u64 (BitVec.ofNat 64 0))) (buf := MV) (iv := BitVec.ofNat 64 k)
    (v := .u64 (BitVec.ofNat 64 0)) (by simp [hmv]) (by simp) (by simp) (by rw [ek]; omega)
    (by simp [Val.ty, hMe])
  refine ⟨_, by rw [initBody, exec_seq_of E1, E2], ?_, fun y hy => ?_, fun y h1 h2 => ?_⟩
  · rw [ek]
    refine ⟨PV.write k (.u64 (~~~(BitVec.ofNat 64 0))), MV.write k (.u64 (BitVec.ofNat 64 0)), by simp, by simp,
      by simp [hPe], by simp [hMe], by simp [hPs], by simp [hMs], fun kk hkk => ?_⟩
    by_cases h : kk = k
    · subst h; simp
    · simp [h, hd kk (by omega)]
  · simp [hy, hl y hy]
  · simp [h1, h2, ha y h1 h2]

/-- Arguments of `lhpc_myers(a, |a|, b, |b|, peq, pv, mv)`. -/
def myersArgsW (a b : List (BitVec 8)) (PEQ PV MV : Buf) : List Arg :=
  [.array (DP.bytes a), .scalar (.u64 (BitVec.ofNat 64 a.length)), .array (DP.bytes b),
   .scalar (.u64 (BitVec.ofNat 64 b.length)), .array PEQ, .array PV, .array MV]

/-- Number of 64-bit blocks for a pattern of length `m`. -/
def nBlocks (m : Nat) : Nat := (m + 63) / 64

theorem nb_val (m : Nat) (hm : 0 < m) (hm' : m < 2 ^ 60) :
    (BitVec.ofNat 64 m - BitVec.ofNat 64 1) >>> 6 + BitVec.ofNat 64 1 = BitVec.ofNat 64 ((m - 1) / 64 + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem lb_val (m : Nat) (hm : 0 < m) (hm' : m < 2 ^ 60) :
    (BitVec.ofNat 64 m - BitVec.ofNat 64 1) &&& BitVec.ofNat 64 63 = BitVec.ofNat 64 ((m - 1) % 64) := by
  apply BitVec.eq_of_toNat_eq
  have : (BitVec.ofNat 64 m - BitVec.ofNat 64 1) = BitVec.ofNat 64 (m - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [this, toNat_and63 _ (by omega)]; simp; omega

/-- **Kernel correctness (IR level).** -/
theorem myers_run (a b : List (BitVec 8)) (PEQ PV MV : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size)
    (hMs : nBlocks a.length ≤ MV.size) :
    ∃ st', myers.run (myersArgsW a b PEQ PV MV) = some (.u64 (BitVec.ofNat 64 (editDist a b)), st') := by
  obtain ⟨S0, hS0, hm0, hn0, ha0, hb0, hpeq0, hpv0, hmv0⟩ : ∃ S0, initState myers.params (myersArgsW a b PEQ PV MV) = some S0 ∧
      S0.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧ S0.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) ∧
      S0.arrs "a" = some (DP.bytes a) ∧ S0.arrs "b" = some (DP.bytes b) ∧ S0.arrs "peq" = some PEQ ∧
      S0.arrs "pv" = some PV ∧ S0.arrs "mv" = some MV := by
    simp [initState, myers, DSL.fn, DSL.arr, DSL.arrMut, DSL.scalar, myersArgsW, argOK, DP.bytes, Buf.ofList,
      hPe, hVe, hMe, Val.ty, List.lookup]
  have hbd := hb
  have hn64 : b.length % 18446744073709551616 = b.length := Nat.mod_eq_of_lt (by omega)
  have hm64 : a.length % 18446744073709551616 = a.length := Nat.mod_eq_of_lt (by omega)
  let S1 := S0.setLocal "score" (.u64 (BitVec.ofNat 64 b.length))
  have E0 : exec ("score" ::= .var "n") S0 = some S1 := exec_assign_of (by simp [hn0])
  have ebody : myers.body = .seq ("score" ::= .var "n")
      (.ite (.bin .lt (.lit (.u64 (BitVec.ofNat 64 0))) (.var "m"))
        (.seq ("nb" ::= .bin .add (.bin .shr (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
              (.lit (.u64 (BitVec.ofNat 64 6)))) (.lit (.u64 (BitVec.ofNat 64 1))))
          (.seq ("last" ::= .bin .sub (.var "nb") (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq ("lb" ::= .bin .band (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
                (.lit (.u64 (BitVec.ofNat 64 63))))
              (.seq peqStmt
                (.seq (.loop "k" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "nb") initBody)
                  (.seq ("score" ::= .var "m")
                    (.loop "j" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "n") columnStmt)))))))
        .skip) := rfl
  rcases Nat.eq_zero_or_pos a.length with hz | hpos
  · -- empty pattern: the answer is |b|
    have ha : a = [] := List.eq_nil_of_length_eq_zero hz
    subst ha
    refine ⟨S1, ?_⟩
    simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, exec_seq_of E0]
    rw [exec_ite_false (by simp [S1, hm0, evalBin, binBV, BinOp.isCmp, cmpBV])]
    simp [myers, DSL.fn, S1]
  -- non-empty pattern
  have hnbv : nBlocks a.length = (a.length - 1) / 64 + 1 := by simp only [nBlocks]; omega
  generalize hnbdef : (a.length - 1) / 64 + 1 = nb at hnbv
  have P : Params a b nb := ⟨hpos, hnbdef.symm, hbd⟩
  have hnb := P.nb_lt
  have hnb0 := P.nb_pos
  let S2 := S1.setLocal "nb" (.u64 (BitVec.ofNat 64 nb))
  let S3 := S2.setLocal "last" (.u64 (BitVec.ofNat 64 (nb - 1)))
  let S4 := S3.setLocal "lb" (.u64 (BitVec.ofNat 64 ((a.length - 1) % 64)))
  have E1 : exec ("nb" ::= .bin .add (.bin .shr (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
      (.lit (.u64 (BitVec.ofNat 64 6)))) (.lit (.u64 (BitVec.ofNat 64 1)))) S1 = some S2 := by
    apply exec_assign_of
    simp only [S1, eval_bin, eval_var, eval_lit, State.setLocal_locals, String.reduceEq, ite_false, hm0,
      Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, Option.map_some,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, ite_true]
    rw [nb_val _ hpos (by omega), hnbdef]
  have E2 : exec ("last" ::= .bin .sub (.var "nb") (.lit (.u64 (BitVec.ofNat 64 1)))) S2 = some S3 := by
    apply exec_assign_of
    simp only [S2, eval_bin, eval_var, eval_lit, State.setLocal_locals, ite_true, Option.bind_some, evalBin,
      binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, ite_false, Option.map_some]
    congr 2; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have E3 : exec ("lb" ::= .bin .band (.bin .sub (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
      (.lit (.u64 (BitVec.ofNat 64 63)))) S3 = some S4 := by
    apply exec_assign_of
    simp only [S3, S2, S1, eval_bin, eval_var, eval_lit, State.setLocal_locals, String.reduceEq, ite_false, hm0,
      Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, Option.map_some]
    rw [lb_val _ hpos (by omega)]
  -- the match table
  obtain ⟨S5, hx5, ⟨PEQ', hP5, hP5s, hPOK⟩, hL5, hA5⟩ := peq_phase a nb PEQ.size (by omega) hnb
    (by rw [← hnbdef]; omega) (by omega) S4
    ⟨by simp [S4, S3, S2, S1, hm0], by simp [S4, S3, S2], by simp [S4, S3, S2, S1, ha0]⟩ PEQ
    (by simp [S4, S3, S2, S1, hpeq0]) hPe rfl
  -- pv/mv initialisation
  obtain ⟨S6, ⟨⟨PV', MV', hpv6, hmv6, hPVe', hMVe', hPVs', hMVs', hinit⟩, hL6, hA6⟩, hx6⟩ :=
    exec_for0 (Inv := IInv PV.size MV.size S5) (n := nb) (st := S5) (i := "k") (hi := .var "nb")
      (body := initBody) (by omega)
      (by show S5.locals "nb" = _; rw [hL5 "nb" (by simp)]; simp [S4, S3, S2])
      (fun k s hk h => init_step PV.size MV.size S5 k (by omega) (by omega) (by omega) s h)
      ⟨⟨PV, MV, by rw [hA5 "pv" (by simp)]; simp [S4, S3, S2, S1, hpv0],
        by rw [hA5 "mv" (by simp)]; simp [S4, S3, S2, S1, hmv0], hVe, hMe, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let S6' := S6.setLocal "k" (.u64 (BitVec.ofNat 64 nb))
  let S7 := S6'.setLocal "score" (.u64 (BitVec.ofNat 64 a.length))
  have L7 : ∀ y, y ∉ ["t", "i", "idx", "k", "score"] → S7.locals y = S4.locals y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [S7, S6', State.setLocal_locals, hy.2.2.2.2, hy.2.2.2.1, ite_false]
    rw [hL6 y hy.2.2.2.1, hL5 y (by simp [hy.1, hy.2.1, hy.2.2.1])]
  have A7 : ∀ y, y ≠ "peq" → y ≠ "pv" → y ≠ "mv" → S7.arrs y = S4.arrs y := by
    intro y h1 h2 h3
    simp only [S7, S6', State.setLocal_arrs]; rw [hA6 y h2 h3, hA5 y h1]
  have E7 : exec ("score" ::= .var "m") S6' = some S7 := by
    apply exec_assign_of
    have := hL6 "m" (by simp); have h5 := hL5 "m" (by simp)
    simp only [S6', eval_var, State.setLocal_locals, String.reduceEq, ite_false, this, h5]
    simp [S4, S3, S2, S1, hm0]
  have hC0 : ColInv a b nb PEQ' 0 S7 := by
    refine ⟨⟨by rw [L7 "nb" (by simp)]; simp [S4, S3, S2], by rw [L7 "last" (by simp)]; simp [S4, S3],
      by rw [L7 "lb" (by simp)]; simp [S4], by rw [A7 "a" (by simp) (by simp) (by simp)]; simp [S4, S3, S2, S1, ha0],
      by rw [A7 "b" (by simp) (by simp) (by simp)]; simp [S4, S3, S2, S1, hb0],
      by simp only [S7, S6', State.setLocal_arrs]; rw [hA6 "peq" (by simp) (by simp)]; exact hP5⟩,
      by simp [S7, dpMat_zero_right a b a.length (Nat.le_refl _)], PV', MV', by simpa [S7, S6'] using hpv6,
      by simpa [S7, S6'] using hmv6, hPVe', hMVe', by omega, by omega, fun kk hkk => ?_⟩
    obtain ⟨h1, h2⟩ := hinit kk hkk
    refine ⟨_, _, h1, h2, fun t ht hm => ?_⟩
    simp only [Nat.not_lt_zero, ite_false]
    rw [dv_zero a b _ hm]
    simp only [BitVec.getLsbD_not, ht, decide_true, Bool.true_and]
    simp
  -- the main loop
  obtain ⟨S8, hC8, hx8⟩ := exec_for0 (Inv := ColInv a b nb PEQ') (n := b.length) (st := S7) (i := "j")
    (hi := .var "n") (body := columnStmt) (by omega)
    (by show S7.locals "n" = _; rw [L7 "n" (by simp)]; simp [S4, S3, S2, S1, hn0])
    (fun j s hj h => column_step a b nb P PEQ' hPOK j hj s h) hC0
  refine ⟨S8.setLocal "j" (.u64 (BitVec.ofNat 64 b.length)), ?_⟩
  simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, exec_seq_of E0]
  rw [exec_ite_true (by simp [S1, hm0, evalBin, binBV, BinOp.isCmp, cmpBV, BitVec.ult,
      Nat.mod_eq_of_lt (show a.length < 2 ^ 64 by omega), hpos]), exec_seq_of E1,
    exec_seq_of E2, exec_seq_of E3, exec_seq_of hx5, exec_seq_of hx6, exec_seq_of E7, hx8]
  have hs := hC8.2.1
  rw [dpMat_full] at hs
  simp [myers, DSL.fn, hs]

theorem myersArgsW_WT (a b : List (BitVec 8)) (PEQ PV MV : Buf) (h1 : (Arg.array PEQ).WT)
    (h2 : (Arg.array PV).WT) (h3 : (Arg.array MV).WT) : ∀ x ∈ myersArgsW a b PEQ PV MV, x.WT := by
  have hbytes : ∀ s : List (BitVec 8), (Arg.array (DP.bytes s)).WT := by
    intro s i v _ hv
    simp only [DP.bytes, Buf.ofList, List.getElem?_map] at hv
    rcases hs : s[i]? with _ | x <;> simp [hs] at hv
    subst hv; simp [Val.ty, DP.bytes, Buf.ofList]
  intro x hx
  simp only [myersArgsW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbytes a
  · trivial
  · exact hbytes b
  · trivial
  · exact h1
  · exact h2
  · exact h3

/-- The verified compiler accepts the kernel (checked by kernel reduction). -/
theorem myers_compiles : (Compiler.compileFunc myers).isSome = true := by decide

/-- **Kernel correctness (C level).**  For the MiniC function `cf` produced by
the verified compiler (and printed by `lhpc` into `lhpc_myers.c`), a call
`lhpc_myers(a, |a|, b, |b|, peq, pv, mv)` with well-typed `uint64_t`
workspaces of at least `256·nb`, `nb`, `nb` cells (`nb = ⌈|a|/64⌉`, arbitrary
initial contents) terminates without undefined behaviour and returns the edit
distance of `a` and `b`, provided `|a| + |b| < 2^60`. -/
theorem myers_C (cf : C.CFunc) (hc : Compiler.compileFunc myers = some cf)
    (a b : List (BitVec 8)) (PEQ PV MV : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size)
    (hMs : nBlocks a.length ≤ MV.size)
    (w1 : (Arg.array PEQ).WT) (w2 : (Arg.array PV).WT) (w3 : (Arg.array MV).WT) :
    ∃ mem', cf.Run (Compiler.argsC (myersArgsW a b PEQ PV MV)) (Compiler.memC (myersArgsW a b PEQ PV MV))
      (.ulong, (editDist a b : Int)) mem' := by
  obtain ⟨st', hrun⟩ := myers_run a b PEQ PV MV hb hPe hVe hMe hPs hVs hMs
  obtain ⟨mem', hR, _⟩ := Compiler.compileFunc_correct myers cf hc _ (myersArgsW_WT a b PEQ PV MV w1 w2 w3) _ _ hrun
  have hd := editDist_le_add a b
  have : (BitVec.ofNat 64 (editDist a b)).toNat = editDist a b := by
    simp [Nat.mod_eq_of_lt (show editDist a b < 2 ^ 64 by omega)]
  refine ⟨mem', ?_⟩
  simpa [Val.toNat, this, Compiler.tyC, Compiler.cty, myers, DSL.fn] using hR

end LeanHPC.Kernels.Myers
