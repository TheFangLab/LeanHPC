/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the pruned Myers kernel

* `prune_round`: one pruned round with threshold `kt` either finds the edit
  distance (when it is `≤ kt`) or establishes that it exceeds `kt` and doubles
  `kt`, exactly like a banded round (`band_round`);
* `myersPrune_run`: the IR function returns `editDist a b`;
* `myersPrune_C`: the same for the compiled C function `lhpc_myers_prune`.
-/
import LeanHPC.Kernels.Myers.PruneColumn
import LeanHPC.Kernels.Myers.BandProof

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

/-! ## Initialisation of the workspaces -/

section
open DSL

def pinitBody : Stmt := block [st "pv" (v "k") (~~~0), st "mv" (v "k") 0, st "sc" (v "k") (blkB (v "k"))]

end

/-- Invariant of the initialisation loop of a pruned round. -/
def PIInv (a : List (BitVec 8)) (szp szm szs : Nat) (st : State) (k : Nat) (s : State) : Prop :=
  (∃ PV MV SC : Buf, s.arrs "pv" = some PV ∧ s.arrs "mv" = some MV ∧ s.arrs "sc" = some SC ∧
    PV.elt = .u64 ∧ MV.elt = .u64 ∧ SC.elt = .u64 ∧ PV.size = szp ∧ MV.size = szm ∧ SC.size = szs ∧
    ∀ q < k, PV.data q = some (.u64 (~~~0#64)) ∧ MV.data q = some (.u64 0#64) ∧
      SC.data q = some (.u64 (BitVec.ofNat 64 (bB a q)))) ∧
  (∀ y, y ≠ "k" → s.locals y = st.locals y) ∧ (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → s.arrs y = st.arrs y)

theorem pinit_step (a : List (BitVec 8)) (szp szm szs : Nat) (st : State)
    (hm : st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length))) (hma : a.length < 2 ^ 60)
    (k : Nat) (hk : k < szp) (hk' : k < szm) (hk'' : k < szs) (hk64 : k < 2 ^ 56)
    (s : State) (h : PIInv a szp szm szs st k s) :
    ∃ s', exec pinitBody (s.setLocal "k" (.u64 (BitVec.ofNat 64 k))) = some s' ∧ PIInv a szp szm szs st (k + 1) s' := by
  obtain ⟨⟨PV, MV, SC, hpv, hmv, hsc, hPe, hMe, hSe, hPs, hMs, hSs, hd⟩, hl, ha⟩ := h
  have ek : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat64 (by omega)
  let s0 := s.setLocal "k" (.u64 (BitVec.ofNat 64 k))
  have hk0 : s0.locals "k" = some (.u64 (BitVec.ofNat 64 k)) := by simp [s0]
  have E1 := exec_store_of (st := s0) (a := "pv") (i := .var "k") (e := ~~~(0 : Expr)) (buf := PV)
    (iv := BitVec.ofNat 64 k) (v := .u64 (~~~0#64)) (by simp [s0, hpv]) (ev_var hk0) rfl (by rw [ek]; omega)
    (by simp [Val.ty, hPe])
  rw [ek] at E1
  let s1 := s0.setArr "pv" (PV.write k (.u64 (~~~0#64)))
  have E2 := exec_store_of (st := s1) (a := "mv") (i := .var "k") (e := (0 : Expr)) (buf := MV)
    (iv := BitVec.ofNat 64 k) (v := .u64 0#64) (by simp [s1, s0, hmv]) (ev_var (by simp [s1, hk0])) rfl
    (by rw [ek]; omega) (by simp [Val.ty, hMe])
  rw [ek] at E2
  let s2 := s1.setArr "mv" (MV.write k (.u64 0#64))
  have hm2 : s2.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by
    simp [s2, s1, s0, hl "m" (by simp), hm]
  have E3 := exec_store_of (st := s2) (a := "sc") (i := .var "k") (e := blkB (DSL.v "k")) (buf := SC)
    (iv := BitVec.ofNat 64 k) (v := .u64 (BitVec.ofNat 64 (bB a k))) (by simp [s2, s1, s0, hsc])
    (ev_var (by simp [s2, s1, hk0])) (ev_blkB (ev_var (by simp [s2, s1, hk0])) hm2 (by omega) (by omega))
    (by rw [ek]; omega) (by simp [Val.ty, hSe])
  rw [ek] at E3
  let s3 := s2.setArr "sc" (SC.write k (.u64 (BitVec.ofNat 64 (bB a k))))
  refine ⟨s3, ?_, ⟨PV.write k (.u64 (~~~0#64)), MV.write k (.u64 0#64), SC.write k (.u64 (BitVec.ofNat 64 (bB a k))),
    by simp [s3, s2, s1], by simp [s3, s2], by simp [s3], by simp [hPe], by simp [hMe], by simp [hSe], by simp [hPs], by simp [hMs],
    by simp [hSs], fun q hq => ?_⟩, fun y hy => ?_, fun y h1 h2 h3 => ?_⟩
  · have E1' : exec (DSL.st "pv" (DSL.v "k") (~~~(0 : Expr))) s0 = some s1 := E1
    have E2' : exec (DSL.st "mv" (DSL.v "k") (0 : Expr)) s1 = some s2 := E2
    have E3' : exec (DSL.st "sc" (DSL.v "k") (blkB (DSL.v "k"))) s2 = some s3 := E3
    simp only [pinitBody, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1', exec_seq_of E2', E3']
  · by_cases h : q = k
    · subst h; simp
    · have := hd q (by omega); simp [h, this]
  · simp [s3, s2, s1, s0, hy, hl y hy]
  · simp [s3, s2, s1, s0, h1, h2, h3, ha y h1 h2 h3]

/-! ## One pruned round -/

/-- Locals written by a pruned round. -/
def proundL : List String := pcolL ++ ["p", "qhi", "res", "done", "kt"]

-- The linter misreports arguments of a `simp only` whose removal breaks the proof.
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem prune_round (a b : List (BitVec 8)) (g : Geo) (C : Ctx a b g) (hK61 : g.kt < 2 ^ 61) (PEQ : Buf)
    (st : State) (hR : PreRound a b g PEQ st)
    (hSC : ∃ SC, st.arrs "sc" = some SC ∧ SC.elt = .u64 ∧ g.nb ≤ SC.size) :
    ∃ st', exec pruneRoundStmt st = some st' ∧
      (∀ y, y ∉ proundL → st'.locals y = st.locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → st'.arrs y = st.arrs y) ∧
      (∃ PV, st'.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ g.nb ≤ PV.size) ∧
      (∃ MV, st'.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ g.nb ≤ MV.size) ∧
      (∃ SC, st'.arrs "sc" = some SC ∧ SC.elt = .u64 ∧ g.nb ≤ SC.size) ∧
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
  have hq := Geo.q_bounds gok
  have hnb := Geo.nb_lt gok
  obtain ⟨hd, hxlo, hxhi⟩ := C.small
  have hed := editDist_le_add a b
  have hnbv : g.nb = (a.length - 1) / 64 + 1 := by simp only [Geo.nb, hm]
  -- p, qhi, lb, fb
  let s1 := st.setLocal "p" (.u64 (BitVec.ofNat 64 g.p))
  let s2 := s1.setLocal "qhi" (.u64 (BitVec.ofNat 64 g.qhi))
  let L0 := g.lbF 0
  let s3 := s2.setLocal "lb" (.u64 (BitVec.ofNat 64 L0))
  let s4 := s3.setLocal "fb" (.u64 (BitVec.ofNat 64 0))
  have E1 : exec ("p" ::= (DSL.v "kt" - DSL.v "diff") >>> 1) st = some s1 := by
    apply exec_assign_of
    have h := ev_shr (s := 1) (ev_sub (x := g.kt) (y := g.diff) (ev_var hR.kt) (ev_var hR.diff) hK1 (by omega))
      (by omega) (by omega)
    exact Eq.trans h (by rfl)
  have E2 : exec ("qhi" ::= DSL.v "p" + DSL.v "xhi") s1 = some s2 :=
    exec_assign_of (ev_add (ev_var (show s1.locals "p" = some (.u64 (BitVec.ofNat 64 g.p)) by simp [s1]))
      (ev_var (show s1.locals "xhi" = some (.u64 (BitVec.ofNat 64 g.xhi)) by simp [s1, hR.xhi])))
  have lm2 : s2.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by simp [s2, s1, hR.m]
  have hlb0 := g.lbF_lt gok 0
  have E3 : exec ("lb" ::= (maxE 1 (DP.minE (DSL.v "m") (DSL.v "qhi")) - 1) >>> 6) s2 = some s3 := by
    apply exec_assign_of
    have h1 := ev_min (x := a.length) (y := g.qhi) (ev_var lm2)
      (ev_var (show s2.locals "qhi" = some (.u64 (BitVec.ofNat 64 g.qhi)) by simp [s2])) (by omega) (by omega)
    have h2 := ev_max (ev_lit s2 1) h1 (by omega) (by omega)
    have h3 := ev_shr (s := 6) (ev_sub h2 (ev_lit s2 1) (by omega) (by omega)) (by omega) (by omega)
    refine Eq.trans h3 ?_
    simp only [L0, Geo.lbF, hm, Nat.zero_add]
  have E4 : exec ("fb" ::= 0) s3 = some s4 := exec_assign_of rfl
  -- workspace initialisation
  obtain ⟨PV0, hpv0, hPVe0, hPVs0⟩ := hR.pv
  obtain ⟨MV0, hmv0, hMVe0, hMVs0⟩ := hR.mv
  obtain ⟨SC0, hsc0, hSCe0, hSCs0⟩ := hSC
  have lm4 : s4.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by simp [s4, s3, lm2]
  obtain ⟨S5, ⟨⟨PV, MV, SC, hpv5, hmv5, hsc5, hPVe, hMVe, hSCe, hPVs, hMVs, hSCs, hinit⟩, hL5, hA5⟩, hx5⟩ :=
    exec_for0 (Inv := PIInv a PV0.size MV0.size SC0.size s4) (n := L0 + 1) (st := s4) (i := "k")
      (hi := .bin .add (.var "lb") (.lit (.u64 (BitVec.ofNat 64 1)))) (body := pinitBody) (by omega)
      (ev_add (ev_var (show s4.locals "lb" = some (.u64 (BitVec.ofNat 64 L0)) by simp [s4, s3])) (ev_lit s4 1))
      (fun k s hk h => pinit_step a PV0.size MV0.size SC0.size s4 lm4 (by omega) k (by omega) (by omega)
        (by omega) (by omega) s h)
      ⟨⟨PV0, MV0, SC0, by simp [s4, s3, s2, s1, hpv0], by simp [s4, s3, s2, s1, hmv0],
        by simp [s4, s3, s2, s1, hsc0], hPVe0, hMVe0, hSCe0, rfl, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let S5' := S5.setLocal "k" (.u64 (BitVec.ofNat 64 (L0 + 1)))
  let s6 := S5'.setLocal "ok" (.u64 (BitVec.ofNat 64 1))
  have E6 : exec ("ok" ::= 1) S5' = some s6 := exec_assign_of rfl
  have l6 : ∀ y, y ≠ "k" → y ≠ "ok" → s6.locals y = s4.locals y := by
    intro y h1 h2; simp [s6, S5', h1, h2, hL5 y h1]
  have a6 : ∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → s6.arrs y = st.arrs y := by
    intro y h1 h2 h3; simp only [s6, S5', State.setLocal_arrs]; rw [hA5 y h1 h2 h3]; simp [s4, s3, s2, s1]
  -- the column loop
  have hRP : PRoundOK a b g.kt g.nb PEQ s6 :=
    ⟨by rw [l6 "m" (by simp) (by simp)]; exact lm4,
      by rw [l6 "n" (by simp) (by simp)]; simp [s4, s3, s2, s1, hR.n],
      by rw [l6 "nb" (by simp) (by simp)]; simp [s4, s3, s2, s1, hR.nb],
      by rw [l6 "kt" (by simp) (by simp)]; simp [s4, s3, s2, s1, hR.kt],
      by rw [a6 "b" (by simp) (by simp) (by simp)]; exact hR.arrB,
      by rw [a6 "peq" (by simp) (by simp) (by simp)]; exact hR.peq, hR.peqOK, hnbv, hK61, by omega, by omega⟩
  have hB0 : bB a L0 ≤ a.length := by unfold bB; omega
  have hC0 : PColB a b g.kt g.nb s6 0 s6 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, PV, MV, SC, by simp [s6, S5', hpv5], by simp [s6, S5', hmv5],
      by simp [s6, S5', hsc5], ⟨hPVe, hMVe, hSCe, by omega, by omega, by omega⟩,
      Or.inl ⟨by simp [s6], fun i => (i : Int), 0, L0, by rw [l6 "fb" (by simp) (by simp)]; simp [s4],
        by rw [l6 "lb" (by simp) (by simp)]; simp [s4, s3], Nat.zero_le _, hlb0, ?_, fun i => by push_cast; omega,
        fun q _ hq => ?_⟩⟩
    · refine colP_init (a := a) (b := b) (g.kt : Int) (bB a L0) hB0 (fun i h1 h2 hr => ?_)
      unfold Rel off at hr
      rw [D_zero_right a b i h2] at hr
      have : g.qhi ≤ bB a L0 ∨ a.length ≤ bB a L0 := by
        simp only [bB, L0, Geo.lbF, hm, Nat.zero_add]; omega
      have hqhi : 2 * (i : Int) ≤ g.kt + a.length - b.length → i ≤ g.qhi := by
        intro h
        simp only [Geo.qhi, Geo.p, Geo.xhi, Geo.diff, hm, hn] at hK1 ⊢
        by_cases c1 : b.length ≤ a.length
        · by_cases c2 : b.length < a.length
          · simp only [c1, c2, ite_true] at hK1 ⊢; omega
          · simp only [c1, c2, ite_true, ite_false] at hK1 ⊢; omega
        · have c2 : ¬ b.length < a.length := by omega
          simp only [c1, c2, ite_false] at hK1 ⊢; omega
      have := hqhi (by omega)
      omega
    · obtain ⟨h1, h2, h3⟩ := hinit q (by omega)
      refine ⟨_, _, h1, h2, Enc.below (B := 0) (by omega) (fun i _ _ => by push_cast; omega), ?_⟩
      rw [h3]; simp
  obtain ⟨Sf, hCf, hxf⟩ := exec_for0 (Inv := PColB a b g.kt g.nb s6) (n := b.length) (st := s6) (i := "j")
    (hi := .var "n") (body := DSL.when (DSL.v "ok" =ᵤ (1 : Expr)) pruneColumnStmt) (by omega)
    (ev_var (show s6.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) by
      rw [l6 "n" (by simp) (by simp)]; simp [s4, s3, s2, s1, hR.n]))
    (fun j s hj h => prune_column_step hRP j hj s h) hC0
  obtain ⟨hLf, hAf, PVf, MVf, SCf, hpvf, hmvf, hscf, ⟨hPVef, hMVef, hSCef, hPVsf, hMVsf, hSCsf⟩, hres⟩ := hCf
  let S9 := Sf.setLocal "j" (.u64 (BitVec.ofNat 64 b.length))
  have l9' : ∀ y, y ∉ pcolL → y ≠ "p" → y ≠ "qhi" → S9.locals y = st.locals y := by
    intro y hy hp hqh
    have hyj : y ≠ "j" := fun h => hy (by simp [h, pcolL])
    have hyk : y ≠ "k" := fun h => hy (by simp [h, pcolL])
    have hyo : y ≠ "ok" := fun h => hy (by simp [h, pcolL])
    have hyl : y ≠ "lb" := fun h => hy (by simp [h, pcolL])
    have hyf : y ≠ "fb" := fun h => hy (by simp [h, pcolL])
    simp only [S9, State.setLocal_locals, hyj, ite_false]
    rw [hLf y hy, l6 y hyk hyo]
    simp [s4, s3, s2, s1, hp, hqh, hyl, hyf]
  have l9 : ∀ y, y ∉ proundL → S9.locals y = st.locals y := by
    intro y hy
    simp only [proundL, List.mem_append, not_or, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact l9' y hy.1 hy.2.1 hy.2.2.1
  have a9 : ∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → S9.arrs y = st.arrs y := by
    intro y h1 h2 h3
    simp only [S9, State.setLocal_arrs]; rw [hAf y h1 h2 h3]; exact a6 y h1 h2 h3
  have hpv9 : S9.arrs "pv" = some PVf := by simp [S9, hpvf]
  have hmv9 : S9.arrs "mv" = some MVf := by simp [S9, hmvf]
  have hsc9 : S9.arrs "sc" = some SCf := by simp [S9, hscf]
  have lkt : S9.locals "kt" = some (.u64 (BitVec.ofNat 64 g.kt)) := by
    rw [l9' "kt" (by simp [pcolL]) (by simp) (by simp)]; exact hR.kt
  have lnb : S9.locals "nb" = some (.u64 (BitVec.ofNat 64 g.nb)) := by
    rw [l9' "nb" (by simp [pcolL]) (by simp) (by simp)]; exact hR.nb
  have ldone : S9.locals "done" = st.locals "done" := l9' "done" (by simp [pcolL]) (by simp) (by simp)
  have hpre : exec pruneRoundStmt st = exec (DSL.if_ (DSL.v "ok" =ᵤ (1 : Expr))
      (DSL.if_ ((DSL.v "lb" + 1 =ᵤ DSL.v "nb") &&& (DSL.ld "sc" (DSL.v "lb") ≤ᵤ DSL.v "kt"))
        (DSL.block ["res" ::= DSL.ld "sc" (DSL.v "lb"), "done" ::= 1])
        ("kt" ::= DSL.v "kt" <<< (1 : Expr)))
      ("kt" ::= DSL.v "kt" <<< (1 : Expr))) S9 := by
    have hx5' : exec (DSL.for_ "k" 0 (DSL.v "lb" + 1) ((DSL.st "pv" (DSL.v "k") (~~~0)).seq
      ((DSL.st "mv" (DSL.v "k") 0).seq (DSL.st "sc" (DSL.v "k") (blkB (DSL.v "k")))))) s4 = some S5' := hx5
    have hxf' : exec (DSL.for_ "j" 0 (DSL.v "n") (DSL.when (DSL.v "ok" =ᵤ (1 : Expr)) pruneColumnStmt)) s6 =
      some S9 := hxf
    simp only [pruneRoundStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of E4]
    rw [exec_seq_of hx5', exec_seq_of E6, exec_seq_of hxf']
  have hdoubled : g.kt < editDist a b →
      exec ("kt" ::= DSL.v "kt" <<< (1 : Expr)) S9 = some (S9.setLocal "kt" (.u64 (BitVec.ofNat 64 (2 * g.kt)))) := by
    intro _
    apply exec_assign_of
    have h := ev_shl (s := 1) (ev_var lkt) (by omega)
    refine Eq.trans h ?_
    congr 3; omega
  have hD : D a b a.length b.length = (editDist a b : Int) := by simp [D, dpMat_full]
  -- the result of the round
  have hcases : (∃ F, S9.locals "ok" = some (.u64 (BitVec.ofNat 64 1)) ∧
        eval S9 ((DSL.v "lb" + 1 =ᵤ DSL.v "nb") &&& (DSL.ld "sc" (DSL.v "lb") ≤ᵤ DSL.v "kt")) =
          some (.bool (decide (F ≤ g.kt))) ∧ (F ≤ g.kt → F = editDist a b ∧
            eval S9 (DSL.ld "sc" (DSL.v "lb")) = some (.u64 (BitVec.ofNat 64 F))) ∧
          (g.kt < F → g.kt < editDist a b)) ∨
      (S9.locals "ok" = some (.u64 (BitVec.ofNat 64 0)) ∧ g.kt < editDist a b) := by
    rcases hres with ⟨hok, V, fb, lb, hfb, hlb, hfl, hlbn, CP, hle, hblk⟩ | ⟨hok, hfail⟩
    · obtain ⟨x, y, _, _, _, hs⟩ := hblk lb hfl (Nat.le_refl _)
      have hVn : 0 ≤ V (bB a lb) := by have := CP.up (bB a lb) (by unfold bB; omega); simp only [D] at this; omega
      have hVle := hle (bB a lb)
      have hbBm : bB a lb ≤ a.length := by unfold bB; omega
      have hfin := colP_final (a := a) (b := b) (g.kt : Int) V (64 * fb) (bB a lb) CP (by omega)
      rw [hD] at hfin
      have hlb9 : S9.locals "lb" = some (.u64 (BitVec.ofNat 64 lb)) := by simp [S9, hlb]
      have hld := ev_ld_sc (e := .var "lb") hsc9 (ev_var hlb9) (by omega) (by omega) hs
      have hc := ev_band (ev_eq (st := S9) (ev_add (ev_var hlb9) (ev_lit S9 1)) (ev_var lnb) (by omega) (by omega))
        (ev_le hld (ev_var lkt) (by omega) (by omega))
      by_cases hfull : lb + 1 = g.nb
      · have hB : bB a lb = a.length := by unfold bB; omega
        refine Or.inl ⟨(V (bB a lb)).toNat, by simp [S9, hok], ?_, fun h => ⟨?_, hld⟩, fun h => ?_⟩
        · simp only [DSL.and_def, DSL.eq_def', DSL.le_def', DSL.add_def, DSL.v_def, DSL.ld_def, DSL.ofNat_def]
          rw [hc]; simp [hfull]
        · have h1 := hfin.1 hB; rw [hB] at h hVn ⊢; have := h1.1 (by omega); omega
        · have h1 := hfin.1 hB; rw [hB] at h hVn; have := h1.2 (by omega); omega
      · have hBlt : bB a lb < a.length := by unfold bB; omega
        have := hfin.2 hBlt
        refine Or.inl ⟨g.kt + 1 + (V (bB a lb)).toNat, by simp [S9, hok], ?_, fun h => by omega,
          fun _ => by omega⟩
        simp only [DSL.and_def, DSL.eq_def', DSL.le_def', DSL.add_def, DSL.v_def, DSL.ld_def, DSL.ofNat_def]
        rw [hc]; simp [hfull]; omega
    · exact Or.inr ⟨by simp [S9, hok], hfail⟩
  have hok1 : ∀ v, S9.locals "ok" = some (.u64 (BitVec.ofNat 64 v)) → v < 2 →
      eval S9 (DSL.v "ok" =ᵤ (1 : Expr)) = some (.bool (decide (v = 1))) := by
    intro v hv hv2
    simp only [DSL.eq_def', DSL.v_def, DSL.ofNat_def]
    exact ev_eq (ev_var hv) (ev_lit S9 1) (by omega) (by omega)
  have hPVo : ∃ PV, S9.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ g.nb ≤ PV.size := ⟨PVf, hpv9, hPVef, hPVsf⟩
  have hMVo : ∃ MV, S9.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ g.nb ≤ MV.size := ⟨MVf, hmv9, hMVef, hMVsf⟩
  have hSCo : ∃ SC, S9.arrs "sc" = some SC ∧ SC.elt = .u64 ∧ g.nb ≤ SC.size := ⟨SCf, hsc9, hSCef, hSCsf⟩
  have hdouble_out : g.kt < editDist a b → ∃ st', exec ("kt" ::= DSL.v "kt" <<< (1 : Expr)) S9 = some st' ∧
      (∀ y, y ∉ proundL → st'.locals y = st.locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → st'.arrs y = st.arrs y) ∧
      (∃ PV, st'.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ g.nb ≤ PV.size) ∧
      (∃ MV, st'.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ g.nb ≤ MV.size) ∧
      (∃ SC, st'.arrs "sc" = some SC ∧ SC.elt = .u64 ∧ g.nb ≤ SC.size) ∧
      st'.locals "kt" = some (.u64 (BitVec.ofNat 64 (2 * g.kt))) ∧ st'.locals "done" = st.locals "done" := by
    intro hlt
    refine ⟨_, hdoubled hlt, fun y hy => ?_, fun y h1 h2 h3 => by simpa using a9 y h1 h2 h3,
      by simpa using hPVo, by simpa using hMVo, by simpa using hSCo, by simp, by simpa using ldone⟩
    have : y ≠ "kt" := fun h => hy (by simp [h, proundL])
    simp [this, l9 y hy]
  rcases hcases with ⟨F, hok, hc, hfound, hnot⟩ | ⟨hok, hfail⟩
  · by_cases hle : F ≤ g.kt
    · obtain ⟨hFD, hld⟩ := hfound hle
      let T := (S9.setLocal "res" (.u64 (BitVec.ofNat 64 F))).setLocal "done" (.u64 (BitVec.ofNat 64 1))
      refine ⟨T, ?_, fun y hy => ?_, fun y h1 h2 h3 => by simpa [T] using a9 y h1 h2 h3,
        by simpa [T] using hPVo, by simpa [T] using hMVo, by simpa [T] using hSCo,
        Or.inl ⟨by omega, by simp [T, hFD], by simp [T]⟩⟩
      · rw [hpre, DSL.if_def, exec_ite_true ((hok1 1 hok (by omega)).trans (by simp)), DSL.if_def,
          exec_ite_true (by rw [hc]; simp [hle])]
        simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
        rw [exec_seq_of (exec_assign_of hld)]
        exact exec_assign_of rfl
      · have h1 : y ≠ "res" := fun h => hy (by simp [h, proundL])
        have h2 : y ≠ "done" := fun h => hy (by simp [h, proundL])
        simp [T, h1, h2, l9 y hy]
    · have hlt := hnot (by omega)
      obtain ⟨st', hx, r1, r2, r3, r4, r5, r6, r7⟩ := hdouble_out hlt
      refine ⟨st', ?_, r1, r2, r3, r4, r5, Or.inr ⟨hlt, r6, r7⟩⟩
      rw [hpre, DSL.if_def, exec_ite_true ((hok1 1 hok (by omega)).trans (by simp)), DSL.if_def,
        exec_ite_false (by rw [hc]; simp [hle])]
      exact hx
  · obtain ⟨st', hx, r1, r2, r3, r4, r5, r6, r7⟩ := hdouble_out hfail
    refine ⟨st', ?_, r1, r2, r3, r4, r5, Or.inr ⟨hfail, r6, r7⟩⟩
    rw [hpre, DSL.if_def, exec_ite_false ((hok1 0 hok (by omega)).trans (by simp))]
    exact hx

/-! ## The hybrid doubling loop -/

/-- Locals written by a round of either kind. -/
def hybL : List String := roundL ++ proundL

/-- The body of the doubling loop: a banded round for small thresholds, a pruned one otherwise. -/
def hybridBody : Stmt :=
  DSL.when (DSL.v "done" =ᵤ (0 : Expr)) (DSL.if_ (DSL.v "kt" <ᵤ (256 : Expr)) bandRoundStmt pruneRoundStmt)

/-- Invariant of the doubling loop after `it` iterations. -/
def HInv (a b : List (BitVec 8)) (S : State) (it : Nat) (s : State) : Prop :=
  (∀ y, y ∉ "it" :: hybL → s.locals y = S.locals y) ∧
  (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → s.arrs y = S.arrs y) ∧
  (∃ PV, s.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ PV.size) ∧
  (∃ MV, s.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ MV.size) ∧
  (∃ SC, s.arrs "sc" = some SC ∧ SC.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ SC.size) ∧
  ((s.locals "done" = some (.u64 (BitVec.ofNat 64 1)) ∧
      s.locals "res" = some (.u64 (BitVec.ofNat 64 (editDist a b)))) ∨
   (s.locals "done" = some (.u64 (BitVec.ofNat 64 0)) ∧ ∃ K, s.locals "kt" = some (.u64 (BitVec.ofNat 64 K)) ∧
      bDiff a.length b.length ≤ K ∧ K < 2 ^ 61 ∧ 2 ^ (it + 6) ≤ K))

theorem hybrid_step (a b : List (BitVec 8)) (PEQ : Buf) (S : State) (hB : BaseOK a b PEQ S)
    (hpos : 0 < a.length) (hbd : a.length + b.length < 2 ^ 60) (it : Nat) (_hit : it < 64) (s : State)
    (hI : HInv a b S it s) :
    ∃ s', exec hybridBody (s.setLocal "it" (.u64 (BitVec.ofNat 64 it))) = some s' ∧ HInv a b S (it + 1) s' := by
  obtain ⟨hL, hA, hPV, hMV, hSC, hD⟩ := hI
  let s0 := s.setLocal "it" (.u64 (BitVec.ofNat 64 it))
  have l0 : ∀ y, y ∉ "it" :: hybL → s0.locals y = S.locals y := by
    intro y hy
    have : y ≠ "it" := fun h => hy (by simp [h])
    simp [s0, this, hL y hy]
  have hPV0 : ∃ PV, s0.arrs "pv" = some PV ∧ PV.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ PV.size := by
    obtain ⟨PV, h1, h2, h3⟩ := hPV; exact ⟨PV, by simp [s0, h1], h2, h3⟩
  have hMV0 : ∃ MV, s0.arrs "mv" = some MV ∧ MV.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ MV.size := by
    obtain ⟨MV, h1, h2, h3⟩ := hMV; exact ⟨MV, by simp [s0, h1], h2, h3⟩
  have hSC0 : ∃ SC, s0.arrs "sc" = some SC ∧ SC.elt = .u64 ∧ (a.length - 1) / 64 + 1 ≤ SC.size := by
    obtain ⟨SC, h1, h2, h3⟩ := hSC; exact ⟨SC, by simp [s0, h1], h2, h3⟩
  have hed := editDist_le_add a b
  rcases hD with ⟨hdone, hres⟩ | ⟨hdone, K, hK, hK1, hK2, hK3⟩
  · -- already done: the round is skipped
    have hc : eval s0 (DSL.v "done" =ᵤ (0 : Expr)) = some (.bool false) := by
      have := ev_eq (st := s0) (e₁ := .var "done") (e₂ := .lit (.u64 (BitVec.ofNat 64 0))) (x := 1) (y := 0)
        (ev_var (by simp [s0, hdone])) (ev_lit s0 0) (by omega) (by omega)
      exact this.trans (by simp)
    refine ⟨s0, by rw [hybridBody, DSL.when_def, exec_ite_false hc]; rfl, l0,
      fun y h1 h2 h3 => by simp [s0, hA y h1 h2 h3], hPV0, hMV0, hSC0,
      Or.inl ⟨by simp [s0, hdone], by simp [s0, hres]⟩⟩
  · -- run a round with threshold `K`
    have hc : eval s0 (DSL.v "done" =ᵤ (0 : Expr)) = some (.bool true) := by
      have := ev_eq (st := s0) (e₁ := .var "done") (e₂ := .lit (.u64 (BitVec.ofNat 64 0))) (x := 0) (y := 0)
        (ev_var (by simp [s0, hdone])) (ev_lit s0 0) (by omega) (by omega)
      exact this.trans (by simp)
    have hkt0 : s0.locals "kt" = some (.u64 (BitVec.ofNat 64 K)) := by simp [s0, hK]
    have hc2 : eval s0 (DSL.v "kt" <ᵤ (256 : Expr)) = some (.bool (decide (K < 256))) := by
      simp only [DSL.lt_def', DSL.v_def, DSL.ofNat_def]
      exact ev_lt (ev_var hkt0) (ev_lit s0 256) (by omega) (by omega)
    let g : Geo := ⟨a.length, b.length, K⟩
    have C : Ctx a b g := ⟨rfl, rfl, ⟨hpos, hK1, hbd, show K < 2 ^ 62 by omega⟩⟩
    have nh : ∀ y ∈ ["m", "n", "nb", "diff", "xlo", "xhi"], y ∉ "it" :: hybL := by
      intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hybL, roundL, colL, proundL, pcolL]
    have hR : PreRound a b g PEQ s0 :=
      ⟨by rw [l0 "m" (nh "m" (by simp))]; exact hB.m, by rw [l0 "n" (nh "n" (by simp))]; exact hB.n,
        by rw [l0 "nb" (nh "nb" (by simp))]; exact hB.nb, by simp [s0, hK]; rfl,
        by rw [l0 "diff" (nh "diff" (by simp))]; exact hB.diff,
        by rw [l0 "xlo" (nh "xlo" (by simp))]; exact hB.xlo,
        by rw [l0 "xhi" (nh "xhi" (by simp))]; exact hB.xhi,
        by simp [s0, hA "a" (by simp) (by simp) (by simp), hB.arrA],
        by simp [s0, hA "b" (by simp) (by simp) (by simp), hB.arrB],
        by simp [s0, hA "peq" (by simp) (by simp) (by simp), hB.peq], hB.peqOK, hPV0, hMV0⟩
    have hdbl : 2 ^ (it + 1 + 6) ≤ 2 * K := by
      rw [show it + 1 + 6 = (it + 6) + 1 by omega, Nat.pow_succ]; omega
    by_cases hsmall : K < 256
    · obtain ⟨s', hx, hL', hA', hPV', hMV', hres⟩ := band_round a b g C PEQ s0 hR
      refine ⟨s', ?_, fun y hy => ?_, fun y h1 h2 h3 => ?_, hPV', hMV', ?_, ?_⟩
      · rw [hybridBody, DSL.when_def, exec_ite_true hc, DSL.if_def, exec_ite_true (by rw [hc2]; simp [hsmall])]
        exact hx
      · have : y ∉ roundL := fun h => hy (by simp [hybL, h])
        rw [hL' y this, l0 y hy]
      · rw [hA' y h1 h2]; simp [s0, hA y h1 h2 h3]
      · obtain ⟨SC, h1, h2, h3⟩ := hSC0; exact ⟨SC, by rw [hA' "sc" (by simp) (by simp)]; exact h1, h2, h3⟩
      · rcases hres with ⟨_, h1, h2⟩ | ⟨hlt, h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · have hlt' : K < editDist a b := hlt
          exact Or.inr ⟨by rw [h2]; simp [s0, hdone], 2 * K, h1, by omega, by omega, hdbl⟩
    · obtain ⟨s', hx, hL', hA', hPV', hMV', hSC', hres⟩ := prune_round a b g C hK2 PEQ s0 hR hSC0
      refine ⟨s', ?_, fun y hy => ?_, fun y h1 h2 h3 => ?_, hPV', hMV', hSC', ?_⟩
      · rw [hybridBody, DSL.when_def, exec_ite_true hc, DSL.if_def, exec_ite_false (by rw [hc2]; simp [hsmall])]
        exact hx
      · have : y ∉ proundL := fun h => hy (by simp [hybL, h])
        rw [hL' y this, l0 y hy]
      · rw [hA' y h1 h2 h3]; simp [s0, hA y h1 h2 h3]
      · rcases hres with ⟨_, h1, h2⟩ | ⟨hlt, h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · have hlt' : K < editDist a b := hlt
          exact Or.inr ⟨by rw [h2]; simp [s0, hdone], 2 * K, h1, by omega, by omega, hdbl⟩

/-! ## The whole kernel -/

/-- Arguments of `lhpc_myers_prune`. -/
def myersArgsP (a b : List (BitVec 8)) (PEQ PV MV SC : Buf) : List Arg :=
  myersArgsW a b PEQ PV MV ++ [.array SC]

theorem myersArgsP_WT (a b : List (BitVec 8)) (PEQ PV MV SC : Buf) (h1 : (Arg.array PEQ).WT)
    (h2 : (Arg.array PV).WT) (h3 : (Arg.array MV).WT) (h4 : (Arg.array SC).WT) :
    ∀ x ∈ myersArgsP a b PEQ PV MV SC, x.WT := by
  intro x hx
  simp only [myersArgsP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | rfl
  · exact myersArgsW_WT a b PEQ PV MV h1 h2 h3 x h
  · exact h4

theorem myersPrune_run (a b : List (BitVec 8)) (PEQ PV MV SC : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64) (hSe : SC.elt = .u64)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size)
    (hMs : nBlocks a.length ≤ MV.size) (hSs : nBlocks a.length ≤ SC.size) :
    ∃ st', myersPrune.run (myersArgsP a b PEQ PV MV SC) = some (.u64 (BitVec.ofNat 64 (editDist a b)), st') := by
  obtain ⟨S0, hS0, hm0, hn0, ha0, hb0, hpeq0, hpv0, hmv0, hsc0⟩ : ∃ S0,
      initState myersPrune.params (myersArgsP a b PEQ PV MV SC) = some S0 ∧
      S0.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧ S0.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) ∧
      S0.arrs "a" = some (DP.bytes a) ∧ S0.arrs "b" = some (DP.bytes b) ∧ S0.arrs "peq" = some PEQ ∧
      S0.arrs "pv" = some PV ∧ S0.arrs "mv" = some MV ∧ S0.arrs "sc" = some SC := by
    simp [initState, myersPrune, DSL.fn, DSL.arr, DSL.arrMut, DSL.scalar, myersArgsP, myersArgsW, argOK, DP.bytes,
      Buf.ofList, hPe, hVe, hMe, hSe, Val.ty, List.lookup]
  have hed := editDist_le_add a b
  let S1 := S0.setLocal "res" (.u64 (BitVec.ofNat 64 b.length))
  have E0 : exec ("res" ::= DSL.v "n") S0 = some S1 := exec_assign_of (ev_var hn0)
  have ebody : myersPrune.body = myersPruneBody := rfl
  rcases Nat.eq_zero_or_pos a.length with hz | hpos
  · -- empty pattern: the answer is |b|
    have ha : a = [] := List.eq_nil_of_length_eq_zero hz
    subst ha
    have lm1 : S1.locals "m" = some (.u64 (BitVec.ofNat 64 0)) := by simp [S1, hm0]
    have hc : eval S1 (0 <ᵤ DSL.v "m") = some (.bool false) := by
      have := ev_lt (st := S1) (x := 0) (y := 0) (ev_lit S1 0) (ev_var lm1) (by omega) (by omega)
      exact this.trans (by simp)
    refine ⟨S1, ?_⟩
    simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody, myersPruneBody, DSL.block_def,
      Stmt.block_cons₂, Stmt.block_one, exec_seq_of E0]
    rw [DSL.when_def, exec_ite_false hc]
    simp [myersPrune, DSL.fn, S1]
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
  have hI0 : HInv a b S8 0 S8 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨PV, ?_, hVe, by omega⟩, ⟨MV, ?_, hMe, by omega⟩,
      ⟨SC, ?_, hSe, by omega⟩,
      Or.inr ⟨by simp [S8], bDiff M N + 64, by simp [S8, S7], Nat.le_add_right _ _, by omega, by simp⟩⟩
    · simp [S8, S7, S6, S5, S4, hA3 "pv" (by simp), S2, S1, hpv0]
    · simp [S8, S7, S6, S5, S4, hA3 "mv" (by simp), S2, S1, hmv0]
    · simp [S8, S7, S6, S5, S4, hA3 "sc" (by simp), S2, S1, hsc0]
  obtain ⟨Sf, hIf, hxf⟩ := exec_for0 (Inv := HInv a b S8) (n := 64) (st := S8) (i := "it")
    (hi := .lit (.u64 (BitVec.ofNat 64 64))) (body := hybridBody) (by omega) rfl
    (fun it s hit hI => hybrid_step a b PEQ' S8 hB hpos hb it hit s hI) hI0
  have hres : Sf.locals "res" = some (.u64 (BitVec.ofNat 64 (editDist a b))) := by
    rcases hIf.2.2.2.2.2 with ⟨_, h⟩ | ⟨_, K, _, _, h1, h2⟩
    · simp [h]
    · simp only [Nat.reduceAdd, Nat.reducePow] at h2; omega
  refine ⟨Sf.setLocal "it" (.u64 (BitVec.ofNat 64 64)), ?_⟩
  have hxf' : exec (DSL.for_ "it" 0 64 (DSL.when (DSL.v "done" =ᵤ 0)
      (DSL.if_ (DSL.v "kt" <ᵤ 256) bandRoundStmt pruneRoundStmt))) S8 =
      some (Sf.setLocal "it" (.u64 (BitVec.ofNat 64 64))) := hxf
  simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, ebody]
  rw [myersPruneBody, DSL.block_def, Stmt.block_cons₂, Stmt.block_one, exec_seq_of E0, DSL.when_def,
    exec_ite_true hc, DSL.block_def]
  simp only [Stmt.block_cons₂, Stmt.block_one]
  rw [exec_seq_of E1, exec_seq_of hx3, exec_seq_of E4, exec_seq_of E5, exec_seq_of E6, exec_seq_of E7,
    exec_seq_of E8, hxf']
  simp [myersPrune, DSL.fn, hres]

/-- The verified compiler accepts the pruned kernel (checked by kernel reduction). -/
theorem myersPrune_compiles : (Compiler.compileFunc myersPrune).isSome = true := by decide

/-- **Pruned kernel correctness (C level).**  The MiniC function produced by the
verified compiler (printed into `lhpc_myers_prune` in `lhpc_myers.c`) returns
the edit distance; `sc` is a fourth workspace of `⌈m/64⌉` words. -/
theorem myersPrune_C (cf : C.CFunc) (hc : Compiler.compileFunc myersPrune = some cf)
    (a b : List (BitVec 8)) (PEQ PV MV SC : Buf) (hb : a.length + b.length < 2 ^ 60)
    (hPe : PEQ.elt = .u64) (hVe : PV.elt = .u64) (hMe : MV.elt = .u64) (hSe : SC.elt = .u64)
    (hPs : 256 * nBlocks a.length ≤ PEQ.size) (hVs : nBlocks a.length ≤ PV.size)
    (hMs : nBlocks a.length ≤ MV.size) (hSs : nBlocks a.length ≤ SC.size)
    (w1 : (Arg.array PEQ).WT) (w2 : (Arg.array PV).WT) (w3 : (Arg.array MV).WT) (w4 : (Arg.array SC).WT) :
    ∃ mem', cf.Run (Compiler.argsC (myersArgsP a b PEQ PV MV SC)) (Compiler.memC (myersArgsP a b PEQ PV MV SC))
      (.ulong, (editDist a b : Int)) mem' := by
  obtain ⟨st', hrun⟩ := myersPrune_run a b PEQ PV MV SC hb hPe hVe hMe hSe hPs hVs hMs hSs
  obtain ⟨mem', hR, _⟩ :=
    Compiler.compileFunc_correct myersPrune cf hc _ (myersArgsP_WT a b PEQ PV MV SC w1 w2 w3 w4) _ _ hrun
  have hd := editDist_le_add a b
  have : (BitVec.ofNat 64 (editDist a b)).toNat = editDist a b := by
    simp [Nat.mod_eq_of_lt (show editDist a b < 2 ^ 64 by omega)]
  refine ⟨mem', ?_⟩
  simpa [Val.toNat, this, Compiler.tyC, Compiler.cty, myersPrune, DSL.fn] using hR

end LeanHPC.Kernels.Myers
