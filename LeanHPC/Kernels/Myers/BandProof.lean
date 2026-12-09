/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the banded Myers kernel

* `band_round`: one round with threshold `kt` either finds the edit distance
  (when it is `≤ kt`) or establishes that it exceeds `kt` and doubles `kt`;
* `myersBand_run`: the IR function returns `editDist a b`;
* `myersBand_C`: the same for the compiled C function `lhpc_myers_band`.
-/
import LeanHPC.Kernels.Myers.BandColumn

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

/-- Locals written by a round. -/
def roundL : List String := colL ++ ["p", "qlo", "qhi", "res", "done", "kt"]

/-- What a round needs from its start state. -/
structure PreRound (a b : List (BitVec 8)) (g : Geo) (PEQ : Buf) (st : State) : Prop where
  m : st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length))
  n : st.locals "n" = some (.u64 (BitVec.ofNat 64 b.length))
  nb : st.locals "nb" = some (.u64 (BitVec.ofNat 64 g.nb))
  kt : st.locals "kt" = some (.u64 (BitVec.ofNat 64 g.kt))
  diff : st.locals "diff" = some (.u64 (BitVec.ofNat 64 g.diff))
  xlo : st.locals "xlo" = some (.u64 (BitVec.ofNat 64 g.xlo))
  xhi : st.locals "xhi" = some (.u64 (BitVec.ofNat 64 g.xhi))
  arrA : st.arrs "a" = some (DP.bytes a)
  arrB : st.arrs "b" = some (DP.bytes b)
  peq : st.arrs "peq" = some PEQ
  peqOK : PeqOK a g.nb PEQ
  pv : ∃ PV, st.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ g.nb ≤ PV.size
  mv : ∃ MV, st.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ g.nb ≤ MV.size

theorem Ctx.small {a b : List (BitVec 8)} {g : Geo} (C : Ctx a b g) :
    g.diff < 2 ^ 60 ∧ g.xlo < 2 ^ 60 ∧ g.xhi < 2 ^ 60 := by
  have := C.ok.bound
  refine ⟨?_, ?_, ?_⟩
  · unfold Geo.diff; split <;> omega
  · unfold Geo.xlo; split <;> omega
  · unfold Geo.xhi; split <;> omega

/-- The score of the last column bounds the edit distance and is exact within the threshold. -/
theorem Ctx.final {a b : List (BitVec 8)} {g : Geo} (C : Ctx a b g) :
    (editDist a b : Int) ≤ FB a b g (g.botF b.length) b.length ∧
    ((editDist a b : Int) ≤ g.kt → FB a b g (g.botF b.length) b.length = editDist a b) := by
  have hm := C.m_eq
  have hn := C.n_eq
  have hb := g.botF_n C.ok
  rw [hn, hm] at hb
  have hD : D a b a.length b.length = (editDist a b : Int) := by simp [D, dpMat_full]
  have := BE_final a b g.topF g.botF (g.kt : Int) (fun j i hj1 hjn hi1 him h1 h2 =>
    g.band_cover C.ok j i hj1 (by omega) hi1 (by omega) (by rw [hm, hn]; exact h1) (by rw [hm, hn]; exact h2))
  rw [hD] at this
  simp only [FB, hb]
  exact this

theorem band_round (a b : List (BitVec 8)) (g : Geo) (C : Ctx a b g) (PEQ : Buf) (st : State)
    (hR : PreRound a b g PEQ st) :
    ∃ st', exec bandRoundStmt st = some st' ∧
      (∀ y, y ∉ roundL → st'.locals y = st.locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → st'.arrs y = st.arrs y) ∧
      (∃ PV, st'.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ g.nb ≤ PV.size) ∧
      (∃ MV, st'.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ g.nb ≤ MV.size) ∧
      ((editDist a b ≤ g.kt ∧ st'.locals "res" = some (.u64 (BitVec.ofNat 64 (editDist a b))) ∧
          st'.locals "done" = some (.u64 (BitVec.ofNat 64 1))) ∨
       (g.kt < editDist a b ∧ st'.locals "kt" = some (.u64 (BitVec.ofNat 64 (2 * g.kt))) ∧
          st'.locals "done" = st.locals "done")) := by
  have gok := C.ok
  have hm := C.m_eq
  have hn := C.n_eq
  have hpos := gok.pos
  have hbd := gok.bound
  have hK1 := gok.kt_ge
  have hK2 := gok.kt_lt
  have hq := Geo.q_bounds gok
  have hnb := Geo.nb_lt gok
  obtain ⟨hd, hxlo, hxhi⟩ := C.small
  -- p, qlo, qhi
  let s1 := st.setLocal "p" (.u64 (BitVec.ofNat 64 g.p))
  let s2 := s1.setLocal "qlo" (.u64 (BitVec.ofNat 64 g.qlo))
  let s3 := s2.setLocal "qhi" (.u64 (BitVec.ofNat 64 g.qhi))
  have E1 : exec ("p" ::= (DSL.v "kt" - DSL.v "diff") >>> 1) st = some s1 := by
    apply exec_assign_of
    have h := ev_shr (s := 1) (ev_sub (x := g.kt) (y := g.diff) (ev_var hR.kt) (ev_var hR.diff) hK1 (by omega))
      (by omega) (by omega)
    exact Eq.trans h (by rfl)
  have E2 : exec ("qlo" ::= DSL.v "p" + DSL.v "xlo") s1 = some s2 :=
    exec_assign_of (ev_add (ev_var (by simp [s1])) (ev_var (by simp [s1, hR.xlo])))
  have E3 : exec ("qhi" ::= DSL.v "p" + DSL.v "xhi") s2 = some s3 :=
    exec_assign_of (ev_add (ev_var (by simp [s2, s1])) (ev_var (by simp [s2, s1, hR.xhi])))
  -- workspace initialisation
  obtain ⟨PV0, hpv0, hPVe0, hPVs0⟩ := hR.pv
  obtain ⟨MV0, hmv0, hMVe0, hMVs0⟩ := hR.mv
  obtain ⟨S4, ⟨⟨PV, MV, hpv4, hmv4, hPVe, hMVe, hPVs, hMVs, hinit⟩, hL4, hA4⟩, hx4⟩ :=
    exec_for0 (Inv := IInv PV0.size MV0.size s3) (n := g.nb) (st := s3) (i := "k") (hi := .var "nb")
      (body := initBody) (by omega) (by simp [s3, s2, s1, hR.nb])
      (fun k s hk h => init_step PV0.size MV0.size s3 k (by omega) (by omega) (by omega) s h)
      ⟨⟨PV0, MV0, by simp [s3, s2, s1, hpv0], by simp [s3, s2, s1, hmv0], hPVe0, hMVe0, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let S4' := S4.setLocal "k" (.u64 (BitVec.ofNat 64 g.nb))
  have l4 : ∀ y, y ≠ "k" → S4'.locals y = s3.locals y := by intro y hy; simp [S4', hy, hL4 y hy]
  have a4 : ∀ y, y ≠ "pv" → y ≠ "mv" → S4'.arrs y = st.arrs y := by
    intro y h1 h2; simp only [S4', State.setLocal_arrs]; rw [hA4 y h1 h2]; simp [s3, s2, s1]
  -- the band of column 0
  let s5 := S4'.setLocal "last" (.u64 (BitVec.ofNat 64 (g.lbF 0)))
  let s6 := s5.setLocal "bot" (.u64 (BitVec.ofNat 64 (g.botF 0)))
  let s7 := s6.setLocal "score" (.u64 (BitVec.ofNat 64 (g.botF 0)))
  have lm4 : S4'.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by
    rw [l4 "m" (by simp)]; simp [s3, s2, s1, hR.m]
  have hlb0 := g.lbF_lt gok 0
  have E5 : exec ("last" ::= (maxE 1 (DP.minE (DSL.v "m") (DSL.v "qhi")) - 1) >>> 6) S4' = some s5 := by
    apply exec_assign_of
    have h1 := ev_min (x := a.length) (y := g.qhi) (ev_var lm4) (ev_var (by rw [l4 "qhi" (by simp)]; simp [s3]))
      (by omega) (by omega)
    have h2 := ev_max (ev_lit S4' 1) h1 (by omega) (by omega)
    have h3 := ev_shr (s := 6) (ev_sub h2 (ev_lit S4' 1) (by omega) (by omega)) (by omega) (by omega)
    refine Eq.trans h3 ?_
    simp only [Geo.lbF, hm, Nat.zero_add]
  have E6 : exec ("bot" ::= DP.minE ((DSL.v "last" + 1) <<< (6 : Expr)) (DSL.v "m")) s5 = some s6 := by
    apply exec_assign_of
    rw [ev_botn (L := g.lbF 0) (M := a.length) (by simp [s5]) (by simp [s5, lm4]) (by omega) (by omega)]
    simp only [Geo.botF, hm]
  have E7 : exec ("score" ::= DSL.v "bot") s6 = some s7 := exec_assign_of (by simp [s6])
  -- the column loop
  have hRound : RoundOK a b g PEQ s7 :=
    ⟨by simp [s7, s6, s5, lm4], by simp [s7, s6, s5, l4 "nb" (by simp), s3, s2, s1, hR.nb],
      by simp [s7, s6, s5, l4 "qlo" (by simp), s3, s2], by simp [s7, s6, s5, l4 "qhi" (by simp), s3],
      by simp [s7, s6, s5, a4 "a" (by simp) (by simp), hR.arrA],
      by simp [s7, s6, s5, a4 "b" (by simp) (by simp), hR.arrB],
      by simp [s7, s6, s5, a4 "peq" (by simp) (by simp), hR.peq], hR.peqOK⟩
  have hC0 : ColB a b g s7 0 s7 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, by simp [s7, s6], ?_, PV, MV,
      by simp [s7, s6, s5, S4', hpv4], by simp [s7, s6, s5, S4', hmv4], hPVe, hMVe, by omega, by omega,
      fun q _ hq => ?_⟩
    · simp [s7, FB, BE_zero]
    · obtain ⟨h1, h2⟩ := hinit q hq
      refine ⟨_, _, h1, h2, fun t ht _ => ?_⟩
      have e : ∀ i : Nat, FB a b g (i + 1) 0 - FB a b g i 0 = 1 := by
        intro i; simp only [FB, BE_zero]; push_cast; omega
      simp only [Nat.not_lt_zero, ite_false, e, BitVec.getLsbD_not, ht, decide_true, Bool.true_and]
      simp
  obtain ⟨S8, hC8, hx8⟩ := exec_for0 (Inv := ColB a b g s7) (n := b.length) (st := s7) (i := "j")
    (hi := .var "n") (body := bandColumnStmt) (by omega)
    (by simp [s7, s6, s5, l4 "n" (by simp), s3, s2, s1, hR.n])
    (fun j s hj h => band_column_step C PEQ s7 hRound j hj s h) hC0
  obtain ⟨hL8, hA8, hbot8, hscore8, PV8, MV8, hpv8, hmv8, hV8⟩ := hC8
  -- the threshold test
  have hfin := C.final
  generalize hF : FB a b g (g.botF b.length) b.length = F at hscore8 hfin
  have hFnn : 0 ≤ F := by rw [← hF]; exact C.nonneg _ _ (by have := g.botF_n gok; rw [hn, hm] at this; omega) (Nat.le_refl _)
  have hFle : F ≤ a.length + b.length := by
    rw [← hF]; have := C.le_add (g.botF b.length) b.length
    have := g.botF_n gok; rw [hn, hm] at this; omega
  let S9 := S8.setLocal "j" (.u64 (BitVec.ofNat 64 b.length))
  have l9' : ∀ y, y ∉ colL → y ≠ "p" → y ≠ "qlo" → y ≠ "qhi" → S9.locals y = st.locals y := by
    intro y hy hp hlo hhi
    have hyj : y ≠ "j" := fun h => hy (by simp [h, colL])
    have hyk : y ≠ "k" := fun h => hy (by simp [h, colL])
    have hyl : y ≠ "last" := fun h => hy (by simp [h, colL])
    have hyb : y ≠ "bot" := fun h => hy (by simp [h, colL])
    have hys : y ≠ "score" := fun h => hy (by simp [h, colL])
    simp only [S9, State.setLocal_locals, hyj, ite_false]
    rw [hL8 y hy]
    simp only [s7, s6, s5, State.setLocal_locals, hyl, hyb, hys, ite_false]
    rw [l4 y hyk]
    simp [s3, s2, s1, hp, hlo, hhi]
  have l9 : ∀ y, y ∉ roundL → S9.locals y = st.locals y := by
    intro y hy
    simp only [roundL, List.mem_append, not_or, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact l9' y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1
  have a9 : ∀ y, y ≠ "pv" → y ≠ "mv" → S9.arrs y = st.arrs y := by
    intro y h1 h2
    simp only [S9, State.setLocal_arrs]; rw [hA8 y h1 h2]
    simp only [s7, s6, s5, State.setLocal_arrs]; exact a4 y h1 h2
  have lsc : S9.locals "score" = some (.u64 (BitVec.ofNat 64 F.toNat)) := by simp [S9, hscore8]
  have lkt : S9.locals "kt" = some (.u64 (BitVec.ofNat 64 g.kt)) := by
    rw [l9' "kt" (by simp [colL]) (by simp) (by simp) (by simp)]; exact hR.kt
  have hcond := ev_le (st := S9) (e₁ := .var "score") (e₂ := .var "kt") (ev_var lsc) (ev_var lkt) (by omega)
    (by omega)
  have hc' : eval S9 (DSL.v "score" ≤ᵤ DSL.v "kt") = some (.bool (decide (F.toNat ≤ g.kt))) := hcond
  have hpre : exec bandRoundStmt st = exec (DSL.if_ (DSL.v "score" ≤ᵤ DSL.v "kt")
      (DSL.block ["res" ::= DSL.v "score", "done" ::= 1]) ("kt" ::= DSL.v "kt" <<< (1 : Expr))) S9 := by
    have hx4' : exec (DSL.for_ "k" 0 (DSL.v "nb") ((DSL.st "pv" (DSL.v "k") (~~~0)).seq
        (DSL.st "mv" (DSL.v "k") 0))) s3 = some S4' := hx4
    have hx8' : exec (DSL.for_ "j" 0 (DSL.v "n") bandColumnStmt) s7 = some S9 := hx8
    simp only [bandRoundStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of hx4', exec_seq_of E5, exec_seq_of E6,
      exec_seq_of E7, exec_seq_of hx8']
  have hpv9 : S9.arrs "pv" = some PV8 := by simp [S9, hpv8]
  have hmv9 : S9.arrs "mv" = some MV8 := by simp [S9, hmv8]
  by_cases hle : F.toNat ≤ g.kt
  · -- found
    have hFD : F = editDist a b := hfin.2 (by omega)
    let T := (S9.setLocal "res" (.u64 (BitVec.ofNat 64 F.toNat))).setLocal "done" (.u64 (BitVec.ofNat 64 1))
    refine ⟨T, ?_, fun y hy => ?_, fun y h1 h2 => ?_, ⟨PV8, by simp [T, hpv9], hV8.1, hV8.2.2.1⟩,
      ⟨MV8, by simp [T, hmv9], hV8.2.1, hV8.2.2.2.1⟩, Or.inl ⟨by omega, ?_, by simp [T]⟩⟩
    · rw [hpre, DSL.if_, exec_ite_true (by rw [hc']; simp [hle])]
      simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
      have e1 : exec ("res" ::= DSL.v "score") S9 = some (S9.setLocal "res" (.u64 (BitVec.ofNat 64 F.toNat))) :=
        exec_assign_of (ev_var lsc)
      rw [exec_seq_of e1]
      exact exec_assign_of rfl
    · have h1 : y ≠ "res" := fun h => hy (by simp [h, roundL])
      have h2 : y ≠ "done" := fun h => hy (by simp [h, roundL])
      simp [T, h1, h2, l9 y hy]
    · simp only [T, State.setLocal_arrs]; exact a9 y h1 h2
    · simp only [T, State.setLocal_locals, String.reduceEq, ite_false, ite_true]
      rw [show F.toNat = editDist a b by omega]
  · -- doubled
    have hlt : g.kt < editDist a b := by
      have := hfin.2; omega
    let T := S9.setLocal "kt" (.u64 (BitVec.ofNat 64 (2 * g.kt)))
    refine ⟨T, ?_, fun y hy => ?_, fun y h1 h2 => ?_, ⟨PV8, by simp [T, hpv9], hV8.1, hV8.2.2.1⟩,
      ⟨MV8, by simp [T, hmv9], hV8.2.1, hV8.2.2.2.1⟩, Or.inr ⟨hlt, by simp [T], ?_⟩⟩
    · rw [hpre, DSL.if_, exec_ite_false (by rw [hc']; simp [hle])]
      apply exec_assign_of
      have h := ev_shl (s := 1) (ev_var lkt) (by omega)
      refine Eq.trans h ?_
      congr 3; omega
    · have h1 : y ≠ "kt" := fun h => hy (by simp [h, roundL])
      simp [T, h1, l9 y hy]
    · simp only [T, State.setLocal_arrs]; exact a9 y h1 h2
    · simp only [T, State.setLocal_locals, String.reduceEq, ite_false]
      exact l9' "done" (by simp [colL]) (by simp) (by simp) (by simp)

/-! ## The doubling loop -/

/-- `|m - n|`, `max 0 (n - m)`, `max 0 (m - n)` and the block count, as in `Geo`. -/
def bDiff (m n : Nat) : Nat := if n ≤ m then m - n else n - m

/-- Facts about the state after the set-up, before the doubling loop. -/
structure BaseOK (a b : List (BitVec 8)) (PEQ : Buf) (S : State) : Prop where
  m : S.locals "m" = some (.u64 (BitVec.ofNat 64 a.length))
  n : S.locals "n" = some (.u64 (BitVec.ofNat 64 b.length))
  nb : S.locals "nb" = some (.u64 (BitVec.ofNat 64 ((a.length - 1) / 64 + 1)))
  diff : S.locals "diff" = some (.u64 (BitVec.ofNat 64 (bDiff a.length b.length)))
  xlo : S.locals "xlo" = some (.u64 (BitVec.ofNat 64 (if a.length < b.length then b.length - a.length else 0)))
  xhi : S.locals "xhi" = some (.u64 (BitVec.ofNat 64 (if b.length < a.length then a.length - b.length else 0)))
  arrA : S.arrs "a" = some (DP.bytes a)
  arrB : S.arrs "b" = some (DP.bytes b)
  peq : S.arrs "peq" = some PEQ
  peqOK : PeqOK a ((a.length - 1) / 64 + 1) PEQ

/-- Invariant of the doubling loop after `it` iterations. -/
def DInv (a b : List (BitVec 8)) (S : State) (it : Nat) (s : State) : Prop :=
  (∀ y, y ∉ "it" :: roundL → s.locals y = S.locals y) ∧ (∀ y, y ≠ "pv" → y ≠ "mv" → s.arrs y = S.arrs y) ∧
  (∃ PV, s.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ PV.size) ∧
  (∃ MV, s.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ MV.size) ∧
  ((s.locals "done" = some (.u64 (BitVec.ofNat 64 1)) ∧
      s.locals "res" = some (.u64 (BitVec.ofNat 64 (editDist a b)))) ∨
   (s.locals "done" = some (.u64 (BitVec.ofNat 64 0)) ∧ ∃ K, s.locals "kt" = some (.u64 (BitVec.ofNat 64 K)) ∧
      bDiff a.length b.length ≤ K ∧ K < 2 ^ 61 ∧ 2 ^ (it + 6) ≤ K))

theorem double_step (a b : List (BitVec 8)) (PEQ : Buf) (S : State) (hB : BaseOK a b PEQ S)
    (hpos : 0 < a.length) (hbd : a.length + b.length < 2 ^ 60) (it : Nat) (_hit : it < 64) (s : State)
    (hI : DInv a b S it s) :
    ∃ s', exec (DSL.when (DSL.v "done" =ᵤ 0) bandRoundStmt) (s.setLocal "it" (.u64 (BitVec.ofNat 64 it))) =
      some s' ∧ DInv a b S (it + 1) s' := by
  obtain ⟨hL, hA, hPV, hMV, hD⟩ := hI
  let s0 := s.setLocal "it" (.u64 (BitVec.ofNat 64 it))
  have l0 : ∀ y, y ∉ "it" :: roundL → s0.locals y = S.locals y := by
    intro y hy
    have : y ≠ "it" := fun h => hy (by simp [h])
    simp [s0, this, hL y hy]
  have hed := editDist_le_add a b
  rcases hD with ⟨hdone, hres⟩ | ⟨hdone, K, hK, hK1, hK2, hK3⟩
  · -- already done: the round is skipped
    have hc : eval s0 (DSL.v "done" =ᵤ 0) = some (.bool false) := by
      have := ev_eq (st := s0) (e₁ := .var "done") (e₂ := .lit (.u64 (BitVec.ofNat 64 0))) (x := 1) (y := 0)
        (ev_var (by simp [s0, hdone])) (ev_lit s0 0) (by omega) (by omega)
      exact this.trans (by simp)
    refine ⟨s0, by rw [DSL.when_def, exec_ite_false hc]; rfl, l0, fun y h1 h2 => by simp [s0, hA y h1 h2],
      ?_, ?_, Or.inl ⟨by simp [s0, hdone], by simp [s0, hres]⟩⟩
    · obtain ⟨PV, h1, h2, h3⟩ := hPV; exact ⟨PV, by simp [s0, h1], h2, h3⟩
    · obtain ⟨MV, h1, h2, h3⟩ := hMV; exact ⟨MV, by simp [s0, h1], h2, h3⟩
  · -- run a round with threshold `K`
    have hc : eval s0 (DSL.v "done" =ᵤ 0) = some (.bool true) := by
      have := ev_eq (st := s0) (e₁ := .var "done") (e₂ := .lit (.u64 (BitVec.ofNat 64 0))) (x := 0) (y := 0)
        (ev_var (by simp [s0, hdone])) (ev_lit s0 0) (by omega) (by omega)
      exact this.trans (by simp)
    let g : Geo := ⟨a.length, b.length, K⟩
    have C : Ctx a b g := ⟨rfl, rfl, ⟨hpos, hK1, hbd, show K < 2 ^ 62 by omega⟩⟩
    have lS : ∀ y, y ∉ "it" :: roundL → s0.locals y = S.locals y := l0
    have hR : PreRound a b g PEQ s0 :=
      ⟨by rw [lS "m" (by simp [roundL, colL])]; exact hB.m, by rw [lS "n" (by simp [roundL, colL])]; exact hB.n,
        by rw [lS "nb" (by simp [roundL, colL])]; exact hB.nb, by simp [s0, hK]; rfl,
        by rw [lS "diff" (by simp [roundL, colL])]; exact hB.diff,
        by rw [lS "xlo" (by simp [roundL, colL])]; exact hB.xlo,
        by rw [lS "xhi" (by simp [roundL, colL])]; exact hB.xhi,
        by simp [s0, hA "a" (by simp) (by simp), hB.arrA], by simp [s0, hA "b" (by simp) (by simp), hB.arrB],
        by simp [s0, hA "peq" (by simp) (by simp), hB.peq], hB.peqOK,
        by obtain ⟨PV, h1, h2, h3⟩ := hPV; exact ⟨PV, by simp [s0, h1], h2, h3⟩,
        by obtain ⟨MV, h1, h2, h3⟩ := hMV; exact ⟨MV, by simp [s0, h1], h2, h3⟩⟩
    obtain ⟨s', hx, hL', hA', hPV', hMV', hres⟩ := band_round a b g C PEQ s0 hR
    refine ⟨s', by rw [DSL.when_def, exec_ite_true hc]; exact hx, fun y hy => ?_, fun y h1 h2 => ?_, hPV', hMV', ?_⟩
    · have : y ∉ roundL := fun h => hy (by simp [h])
      rw [hL' y this, l0 y hy]
    · rw [hA' y h1 h2]; simp [s0, hA y h1 h2]
    · rcases hres with ⟨_, h1, h2⟩ | ⟨hlt, h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · have hlt' : K < editDist a b := hlt
        refine Or.inr ⟨by rw [h2]; simp [s0, hdone], 2 * K, h1, by omega, by omega, ?_⟩
        rw [show it + 1 + 6 = (it + 6) + 1 by omega, Nat.pow_succ]; omega

/-! ## The whole kernel -/

theorem myersBand_run (a b : List (BitVec 8)) (PEQ PV MV : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size)
    (hMs : nBlocks a.length ≤ MV.size) :
    ∃ st', myersBand.run (myersArgsW a b PEQ PV MV) = some (.u64 (BitVec.ofNat 64 (editDist a b)), st') := by
  obtain ⟨S0, hS0, hm0, hn0, ha0, hb0, hpeq0, hpv0, hmv0⟩ : ∃ S0,
      initState myersBand.params (myersArgsW a b PEQ PV MV) = some S0 ∧
      S0.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧ S0.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) ∧
      S0.arrs "a" = some (DP.bytes a) ∧ S0.arrs "b" = some (DP.bytes b) ∧ S0.arrs "peq" = some PEQ ∧
      S0.arrs "pv" = some PV ∧ S0.arrs "mv" = some MV := by
    simp [initState, myersBand, DSL.fn, DSL.arr, DSL.arrMut, DSL.scalar, myersArgsW, argOK, DP.bytes, Buf.ofList,
      hPe, hVe, hMe, Val.ty, List.lookup]
  have hed := editDist_le_add a b
  let S1 := S0.setLocal "res" (.u64 (BitVec.ofNat 64 b.length))
  have E0 : exec ("res" ::= DSL.v "n") S0 = some S1 := exec_assign_of (ev_var hn0)
  have ebody : myersBand.body = myersBandBody := rfl
  rcases Nat.eq_zero_or_pos a.length with hz | hpos
  · -- empty pattern: the answer is |b|
    have ha : a = [] := List.eq_nil_of_length_eq_zero hz
    subst ha
    have lm1 : S1.locals "m" = some (.u64 (BitVec.ofNat 64 0)) := by simp [S1, hm0]
    have hc : eval S1 (0 <ᵤ DSL.v "m") = some (.bool false) := by
      have := ev_lt (st := S1) (x := 0) (y := 0) (ev_lit S1 0) (ev_var lm1) (by omega) (by omega)
      exact this.trans (by simp)
    refine ⟨S1, ?_⟩
    simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, myersBandBody, DSL.block_def,
      Stmt.block_cons₂, Stmt.block_one, exec_seq_of E0]
    rw [DSL.when_def, exec_ite_false hc]
    simp [myersBand, DSL.fn, S1]
  -- non-empty pattern
  let nb := (a.length - 1) / 64 + 1
  have hnbB : nBlocks a.length = nb := by simp only [nBlocks, nb]; omega
  have hnbv : nb = (a.length - 1) / 64 + 1 := rfl
  have hnb : 256 * nb < 2 ^ 63 := by omega
  have lm1 : S1.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by simp [S1, hm0]
  have hc : eval S1 (0 <ᵤ DSL.v "m") = some (.bool true) := by
    have := ev_lt (st := S1) (x := 0) (y := a.length) (ev_lit S1 0) (ev_var lm1) (by omega) (by omega)
    exact this.trans (by simp [hpos])
  let S2 := S1.setLocal "nb" (.u64 (BitVec.ofNat 64 nb))
  have E1 : exec ("nb" ::= ((DSL.v "m" - 1) >>> 6) + 1) S1 = some S2 := by
    apply exec_assign_of
    have h := ev_add (ev_shr (s := 6) (ev_sub (x := a.length) (y := 1) (ev_var lm1) (ev_lit S1 1)
      (by omega) (by omega)) (by omega) (by omega)) (ev_lit S1 1)
    exact h.trans rfl
  obtain ⟨S3, hx3, ⟨PEQ', hP3, hP3s, hPOK⟩, hL3, hA3⟩ := peq_phase a nb PEQ.size (by omega) hnb
    (by omega) (by omega) S2 ⟨by simp [S2, S1, hm0], by simp [S2], by simp [S2, S1, ha0]⟩ PEQ
    (by simp [S2, S1, hpeq0]) hPe rfl
  have l3 : ∀ y, y ∉ ["t", "i", "idx"] → y ≠ "nb" → y ≠ "res" → S3.locals y = S0.locals y := by
    intro y h h1 h2; rw [hL3 y h]; simp [S2, S1, h1, h2]
  have lm3 : S3.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by
    rw [l3 "m" (by simp) (by simp) (by simp)]; exact hm0
  have ln3 : S3.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) := by
    rw [l3 "n" (by simp) (by simp) (by simp)]; exact hn0
  let M := a.length
  let N := b.length
  let S4 := S3.setLocal "diff" (.u64 (BitVec.ofNat 64 (bDiff M N)))
  let S5 := S4.setLocal "xlo" (.u64 (BitVec.ofNat 64 (if M < N then N - M else 0)))
  let S6 := S5.setLocal "xhi" (.u64 (BitVec.ofNat 64 (if N < M then M - N else 0)))
  let S7 := S6.setLocal "kt" (.u64 (BitVec.ofNat 64 (bDiff M N + 64)))
  let S8 := S7.setLocal "done" (.u64 (BitVec.ofNat 64 0))
  have E4 : exec ("diff" ::= DSL.sel (DSL.v "n" ≤ᵤ DSL.v "m") (DSL.v "m" - DSL.v "n") (DSL.v "n" - DSL.v "m")) S3 =
      some S4 := by
    apply exec_assign_of
    simp only [DSL.sel_def, DSL.le_def', DSL.sub_def, DSL.v_def]
    by_cases h : N ≤ M
    · rw [ev_sel_any (ev_le (ev_var ln3) (ev_var lm3) (by omega) (by omega))
        (ev_sub (ev_var lm3) (ev_var ln3) h (by omega)) (ev_sub_any (ev_var ln3) (ev_var lm3))]
      simp [h, bDiff, M, N]
    · rw [ev_sel_any (ev_le (ev_var ln3) (ev_var lm3) (by omega) (by omega))
        (ev_sub_any (ev_var lm3) (ev_var ln3)) (ev_sub (ev_var ln3) (ev_var lm3) (by omega) (by omega))]
      simp [h, bDiff, M, N]
  have lm4 : S4.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by simp [S4, lm3]
  have ln4 : S4.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) := by simp [S4, ln3]
  have E5 : exec ("xlo" ::= DSL.sel (DSL.v "m" <ᵤ DSL.v "n") (DSL.v "n" - DSL.v "m") 0) S4 = some S5 := by
    apply exec_assign_of
    simp only [DSL.sel_def, DSL.lt_def', DSL.sub_def, DSL.v_def, DSL.ofNat_def]
    by_cases h : M < N
    · rw [ev_sel_any (ev_lt (ev_var lm4) (ev_var ln4) (by omega) (by omega))
        (ev_sub (ev_var ln4) (ev_var lm4) (by omega) (by omega)) (ev_lit S4 0)]
      simp [h, M, N]
    · rw [ev_sel_any (ev_lt (ev_var lm4) (ev_var ln4) (by omega) (by omega))
        (ev_sub_any (ev_var ln4) (ev_var lm4)) (ev_lit S4 0)]
      simp [h, M, N]
  have lm5 : S5.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by simp [S5, lm4]
  have ln5 : S5.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) := by simp [S5, ln4]
  have E6 : exec ("xhi" ::= DSL.sel (DSL.v "n" <ᵤ DSL.v "m") (DSL.v "m" - DSL.v "n") 0) S5 = some S6 := by
    apply exec_assign_of
    simp only [DSL.sel_def, DSL.lt_def', DSL.sub_def, DSL.v_def, DSL.ofNat_def]
    by_cases h : N < M
    · rw [ev_sel_any (ev_lt (ev_var ln5) (ev_var lm5) (by omega) (by omega))
        (ev_sub (ev_var lm5) (ev_var ln5) (by omega) (by omega)) (ev_lit S5 0)]
      simp [h, M, N]
    · rw [ev_sel_any (ev_lt (ev_var ln5) (ev_var lm5) (by omega) (by omega))
        (ev_sub_any (ev_var lm5) (ev_var ln5)) (ev_lit S5 0)]
      simp [h, M, N]
  have hdb : bDiff M N < 2 ^ 60 := by unfold bDiff; split <;> omega
  have E7 : exec ("kt" ::= DSL.v "diff" + 64) S6 = some S7 :=
    exec_assign_of (ev_add (ev_var (by simp [S6, S5, S4])) (ev_lit S6 64))
  have E8 : exec ("done" ::= 0) S7 = some S8 := exec_assign_of rfl
  -- the doubling loop
  have hB : BaseOK a b PEQ' S8 :=
    ⟨by simp [S8, S7, S6, S5, S4, lm3], by simp [S8, S7, S6, S5, S4, ln3],
      by simp [S8, S7, S6, S5, S4]; rw [hL3 "nb" (by simp)]; simp [S2]; rfl,
      by simp [S8, S7, S6, S5, S4]; rfl, by simp [S8, S7, S6, S5]; rfl, by simp [S8, S7, S6]; rfl,
      by simp [S8, S7, S6, S5, S4, hA3 "a" (by simp), S2, S1, ha0],
      by simp [S8, S7, S6, S5, S4, hA3 "b" (by simp), S2, S1, hb0], by simp [S8, S7, S6, S5, S4, hP3], hPOK⟩
  have hI0 : DInv a b S8 0 S8 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, ⟨PV, ?_, hVe, by omega⟩, ⟨MV, ?_, hMe, by omega⟩,
      Or.inr ⟨by simp [S8], bDiff M N + 64, by simp [S8, S7], Nat.le_add_right _ _, by omega, by simp⟩⟩
    · simp [S8, S7, S6, S5, S4, hA3 "pv" (by simp), S2, S1, hpv0]
    · simp [S8, S7, S6, S5, S4, hA3 "mv" (by simp), S2, S1, hmv0]
  obtain ⟨Sf, hIf, hxf⟩ := exec_for0 (Inv := DInv a b S8) (n := 64) (st := S8) (i := "it")
    (hi := .lit (.u64 (BitVec.ofNat 64 64))) (body := DSL.when (DSL.v "done" =ᵤ 0) bandRoundStmt) (by omega) rfl
    (fun it s hit hI => double_step a b PEQ' S8 hB hpos hb it hit s hI) hI0
  have hres : Sf.locals "res" = some (.u64 (BitVec.ofNat 64 (editDist a b))) := by
    rcases hIf.2.2.2.2 with ⟨_, h⟩ | ⟨_, K, _, _, h1, h2⟩
    · simp [h]
    · simp only [Nat.reduceAdd, Nat.reducePow] at h2; omega
  refine ⟨Sf.setLocal "it" (.u64 (BitVec.ofNat 64 64)), ?_⟩
  have hxf' : exec (DSL.for_ "it" 0 64 (DSL.when (DSL.v "done" =ᵤ 0) bandRoundStmt)) S8 =
      some (Sf.setLocal "it" (.u64 (BitVec.ofNat 64 64))) := hxf
  simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody]
  rw [myersBandBody, DSL.block_def, Stmt.block_cons₂, Stmt.block_one, exec_seq_of E0, DSL.when_def,
    exec_ite_true hc, DSL.block_def]
  simp only [Stmt.block_cons₂, Stmt.block_one]
  rw [exec_seq_of E1, exec_seq_of hx3, exec_seq_of E4, exec_seq_of E5, exec_seq_of E6, exec_seq_of E7,
    exec_seq_of E8, hxf']
  simp [myersBand, DSL.fn, hres]

/-- The verified compiler accepts the banded kernel (checked by kernel reduction). -/
theorem myersBand_compiles : (Compiler.compileFunc myersBand).isSome = true := by decide

/-- **Banded kernel correctness (C level).**  The MiniC function produced by the
verified compiler (printed into `lhpc_myers_band` in `lhpc_myers.c`) returns the
edit distance, under the same contract as `myers_C`. -/
theorem myersBand_C (cf : C.CFunc) (hc : Compiler.compileFunc myersBand = some cf)
    (a b : List (BitVec 8)) (PEQ PV MV : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size)
    (hMs : nBlocks a.length ≤ MV.size)
    (w1 : (Arg.array PEQ).WT) (w2 : (Arg.array PV).WT) (w3 : (Arg.array MV).WT) :
    ∃ mem', cf.Run (Compiler.argsC (myersArgsW a b PEQ PV MV)) (Compiler.memC (myersArgsW a b PEQ PV MV))
      (.ulong, (editDist a b : Int)) mem' := by
  obtain ⟨st', hrun⟩ := myersBand_run a b PEQ PV MV hb hPe hVe hMe hPs hVs hMs
  obtain ⟨mem', hR, _⟩ :=
    Compiler.compileFunc_correct myersBand cf hc _ (myersArgsW_WT a b PEQ PV MV w1 w2 w3) _ _ hrun
  have hd := editDist_le_add a b
  have : (BitVec.ofNat 64 (editDist a b)).toNat = editDist a b := by
    simp [Nat.mod_eq_of_lt (show editDist a b < 2 ^ 64 by omega)]
  refine ⟨mem', ?_⟩
  simpa [Val.toNat, this, Compiler.tyC, Compiler.cty, myersBand, DSL.fn] using hR

end LeanHPC.Kernels.Myers
