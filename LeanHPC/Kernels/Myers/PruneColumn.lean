/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the pruned Myers kernel: one column

During a pruned round with threshold `K`, the state after column `j` either
has `ok = 0` and `K < editDist a b`, or has `ok = 1` and encodes a column
vector `V` with `ColP K j V (64 fb) (bB lb)` (`Algo.Myers.Prune`): blocks
`fb … lb` of `pv`/`mv` hold the vertical deltas of `V`, and `sc[q]` holds
`V (bB q)`.  `prune_column_step` shows that one column preserves this.
-/
import LeanHPC.Kernels.Myers.PruneKernel
import LeanHPC.Kernels.Myers.BandColumn
import LeanHPC.Algo.Myers.Prune

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

section
variable (a : List (BitVec 8))

/-- Bottom row of block `q`. -/
def bB (q : Nat) : Nat := min (64 * (q + 1)) a.length

/-- Block `q` of the column vector `V` is encoded by `x` (`Pv`) and `y` (`Mv`). -/
def Enc (V : Nat → Int) (q : Nat) (x y : BitVec 64) : Prop :=
  ∀ t < 64, 64 * q + t < a.length →
    x.getLsbD t = decide (V (64 * q + t + 1) - V (64 * q + t) = 1) ∧
    y.getLsbD t = decide (V (64 * q + t + 1) - V (64 * q + t) = -1)

/-- Block `q` of the workspaces holds column `V`: its deltas and its bottom score. -/
def BlkData (V : Nat → Int) (PV MV SC : Buf) (q : Nat) : Prop :=
  ∃ x y, PV.data q = some (.u64 x) ∧ MV.data q = some (.u64 y) ∧ Enc a V q x y ∧
    SC.data q = some (.u64 (BitVec.ofNat 64 (V (bB a q)).toNat))

/-- Element types and sizes of the three per-block workspaces. -/
def BufsOK (nb : Nat) (PV MV SC : Buf) : Prop :=
  PV.elt = .u64 ∧ MV.elt = .u64 ∧ SC.elt = .u64 ∧ nb ≤ PV.size ∧ nb ≤ MV.size ∧ nb ≤ SC.size

end

theorem Enc.agree {a : List (BitVec 8)} {V W : Nat → Int} {q : Nat} {x y : BitVec 64}
    (h : Enc a V q x y) (hVW : ∀ i, i ≤ bB a q → V i = W i) : Enc a W q x y := by
  intro t ht hm
  have e1 := hVW (64 * q + t + 1) (by unfold bB; omega)
  have e0 := hVW (64 * q + t) (by unfold bB; omega)
  rw [← e1, ← e0]; exact h t ht hm

theorem BlkData.agree {a : List (BitVec 8)} {V W : Nat → Int} {PV MV SC : Buf} {q : Nat}
    (h : BlkData a V PV MV SC q) (hVW : ∀ i, i ≤ bB a q → V i = W i) : BlkData a W PV MV SC q := by
  obtain ⟨x, y, hx, hy, he, hs⟩ := h
  exact ⟨x, y, hx, hy, he.agree hVW, by rw [← hVW _ (Nat.le_refl _)]; exact hs⟩

/-- A block below the computed region (vertical deltas `+1`) is encoded by `~0`, `0`. -/
theorem Enc.below {a : List (BitVec 8)} {V : Nat → Int} {q B : Nat} (hB : B ≤ 64 * q)
    (hb : ∀ i, B ≤ i → i < a.length → V (i + 1) - V i = 1) : Enc a V q (~~~0#64) 0#64 := by
  intro t ht hm
  have := hb (64 * q + t) (by omega) hm
  rw [this]
  simp only [BitVec.getLsbD_not, ht, decide_true, Bool.true_and]
  simp

/-- Below `B`, `V (B + d) = V B + d`. -/
theorem below_add {m : Nat} {V : Nat → Int} {B : Nat} (hb : ∀ i, B ≤ i → i < m → V (i + 1) - V i = 1) :
    ∀ d, B + d ≤ m → V (B + d) = V B + d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have := hb (B + d) (by omega) (by omega)
    rw [show B + (d + 1) = B + d + 1 by omega]
    push_cast; have := ih (by omega); omega

/-- `blockStep_correct_gen` for the next column `colP V j T Bx` of the pruned algorithm. -/
theorem enc_colP {a b : List (BitVec 8)} (k : Int) (j : Nat) (hj : j < b.length) (V : Nat → Int) (T B Bx : Nat)
    (C : ColP (a := a) (b := b) k j V T B) (hBx : B ≤ Bx) (hBxm : Bx ≤ a.length)
    (hext : B < a.length → Rel a b k B j → B < Bx)
    (q : Nat) (hq1 : T ≤ 64 * q) (hq3 : bB a q ≤ Bx) (x y eqv : BitVec 64) (hxy : Enc a V q x y)
    (heq : ∀ t (_ : t < 64) (hm : 64 * q + t < a.length), eqv.getLsbD t = decide ((a[64 * q + t]'hm).toNat = b[j].toNat)) :
    let W := colP a b V j T Bx
    let o := blockStep x y eqv (decide (W (64 * q) - V (64 * q) = 1)) (decide (W (64 * q) - V (64 * q) = -1))
    Enc a W q o.pv o.mv ∧
    ∀ t < 64, 64 * q + t < a.length →
      o.ph.getLsbD t = decide (W (64 * q + t + 1) - V (64 * q + t + 1) = 1) ∧
      o.mh.getLsbD t = decide (W (64 * q + t + 1) - V (64 * q + t + 1) = -1) := by
  intro W o
  have hdh := (colP_ext k j hj V T B Bx C hBx hBxm hext).2.2.2.1
  let F : Nat → Nat → Int := fun r c => if c = j then V r else W r
  have hF0 : ∀ r, F r j = V r := fun r => by simp [F]
  have hF1 : ∀ r, F r (j + 1) = W r := fun r => by simp [F]
  by_cases hq : 64 * q < a.length
  · let v := min 64 (a.length - 64 * q)
    have H := blockStep_correct_gen (by decide : 0 < 64) F (fun i => decide (a[i]? = b[j]?))
      x y eqv (decide (W (64 * q) - V (64 * q) = 1)) (decide (W (64 * q) - V (64 * q) = -1)) j (64 * q) v (by omega)
      (fun kk hk => by
        simp only [hF0, hF1]
        have := colP_comp (a := a) (b := b) V j T Bx (64 * q + kk) (by omega) (by unfold bB at hq3; omega)
        rw [mc_ite] at this
        exact this)
      (fun kk hk => by simp only [hF0]; exact C.dv (64 * q + kk) (by omega))
      (by simp only [hF0, hF1]; exact hdh (64 * q) (by unfold bB at hq3; omega))
      (fun t ht => by simp only [hF0]; exact (hxy t (by omega) (by omega)).1)
      (fun t ht => by simp only [hF0]; exact (hxy t (by omega) (by omega)).2)
      (fun t ht => by
        rw [heq t (by omega) (by omega)]
        simp [List.getElem?_eq_getElem (show 64 * q + t < a.length by omega), List.getElem?_eq_getElem hj,
          BitVec.toNat_inj])
      (by simp only [hF0, hF1]) (by simp only [hF0, hF1])
    refine ⟨fun t ht hm' => ?_, fun t ht hm' => ?_⟩
    · have := H t (by omega); simp only [hF0, hF1] at this; exact ⟨this.2.2.1, this.2.2.2⟩
    · have := H t (by omega); simp only [hF0, hF1] at this; exact ⟨this.1, this.2.1⟩
  · exact ⟨fun t _ hm => absurd hm (by omega), fun t _ hm => absurd hm (by omega)⟩

/-! ## Evaluating the pruning arithmetic -/

section
open DSL

theorem ev_band {st : State} {e₁ e₂ : Expr} {x y : Bool} (h₁ : eval st e₁ = some (.bool x))
    (h₂ : eval st e₂ = some (.bool y)) : eval st (.bin .band e₁ e₂) = some (.bool (x && y)) := by
  simp [h₁, h₂, evalBin, binBool]

theorem ev_bor {st : State} {e₁ e₂ : Expr} {x y : Bool} (h₁ : eval st e₁ = some (.bool x))
    (h₂ : eval st e₂ = some (.bool y)) : eval st (.bin .bor e₁ e₂) = some (.bool (x || y)) := by
  simp [h₁, h₂, evalBin, binBool]

theorem ev_lor {st : State} {e₁ e₂ : Expr} {x y : Bool} (h₁ : eval st e₁ = some (.bool x))
    (h₂ : eval st e₂ = some (.bool y)) : eval st (lor e₁ e₂) = some (.bool (x || y)) := by
  simp only [lor, DSL.sel_def]; rw [ev_sel_any h₁ h₁ h₂]; cases x <;> rfl

theorem ev_land {st : State} {e₁ e₂ : Expr} {x y : Bool} (h₁ : eval st e₁ = some (.bool x))
    (h₂ : eval st e₂ = some (.bool y)) : eval st (land e₁ e₂) = some (.bool (x && y)) := by
  simp only [land, DSL.sel_def]; rw [ev_sel_any h₁ h₂ h₁]; cases x <;> rfl

/-- `blkB q = min ((q + 1) << 6) m`. -/
theorem ev_blkB {st : State} {e : Expr} {L M : Nat} (hL : eval st e = some (.u64 (BitVec.ofNat 64 L)))
    (hM : st.locals "m" = some (.u64 (BitVec.ofNat 64 M))) (hLb : L < 2 ^ 56) (hMb : M < 2 ^ 62) :
    eval st (blkB e) = some (.u64 (BitVec.ofNat 64 (min (64 * (L + 1)) M))) := by
  have h1 := ev_shl (ev_add hL (ev_lit st 1)) (show 6 < 64 by omega)
  rw [show (L + 1) * 2 ^ 6 = 64 * (L + 1) by omega] at h1
  exact ev_min h1 (ev_var hM) (by omega) (by omega)

/-- `absd x y = |x - y|`. -/
theorem ev_absd {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (.u64 (BitVec.ofNat 64 x)))
    (h₂ : eval st e₂ = some (.u64 (BitVec.ofNat 64 y))) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    eval st (absd e₁ e₂) = some (.u64 (BitVec.ofNat 64 (if y ≤ x then x - y else y - x))) := by
  simp only [absd, DSL.sel_def, DSL.le_def', DSL.sub_def]
  by_cases h : y ≤ x
  · rw [ev_sel_any (ev_le h₂ h₁ hy hx) (ev_sub h₁ h₂ h hx) (ev_sub_any h₂ h₁)]; simp [h]
  · rw [ev_sel_any (ev_le h₂ h₁ hy hx) (ev_sub_any h₁ h₂) (ev_sub h₂ h₁ (by omega) hy)]; simp [h]

/-- The score test `irrelE s B lo`. -/
theorem ev_irrel {st : State} {es eB elo : Expr} {K N M J s B lo : Nat}
    (hK : st.locals "kt" = some (.u64 (BitVec.ofNat 64 K))) (hN : st.locals "n" = some (.u64 (BitVec.ofNat 64 N)))
    (hM : st.locals "m" = some (.u64 (BitVec.ofNat 64 M))) (hJ : st.locals "jj" = some (.u64 (BitVec.ofNat 64 J)))
    (hs : eval st es = some (.u64 (BitVec.ofNat 64 s))) (hB : eval st eB = some (.u64 (BitVec.ofNat 64 B)))
    (hlo : eval st elo = some (.u64 (BitVec.ofNat 64 lo)))
    (b1 : K < 2 ^ 61) (b2 : N < 2 ^ 61) (b3 : M < 2 ^ 61) (b4 : J < 2 ^ 61) (b5 : s < 2 ^ 61) (b6 : B < 2 ^ 61)
    (b7 : lo < 2 ^ 61) :
    eval st (irrelE es eB elo) =
      some (.bool (decide (K + B + N < s + M + J) || decide (K + B + M + J < s + 2 * lo + 2 + N))) := by
  simp only [irrelE, DSL.lt_def', DSL.add_def, DSL.shl_def, DSL.v_def, DSL.ofNat_def]
  have l1 := ev_add (ev_add (ev_var hK) hB) (ev_var hN)
  have r1 := ev_add (ev_add hs (ev_var hM)) (ev_var hJ)
  have l2 := ev_add (ev_add (ev_add (ev_var hK) hB) (ev_var hM)) (ev_var hJ)
  have hsh := ev_shl (s := 1) hlo (by omega)
  have r2 := ev_add (ev_add (ev_add hs hsh) (ev_lit st 2)) (ev_var hN)
  rw [ev_lor (ev_lt l1 r1 (by omega) (by omega)) (ev_lt l2 r2 (by omega) (by omega))]
  congr 3
  rw [show lo * 2 ^ 1 = 2 * lo by omega]

/-- The row-0 test. -/
theorem ev_row0 {st : State} {K N M J : Nat}
    (hK : st.locals "kt" = some (.u64 (BitVec.ofNat 64 K))) (hN : st.locals "n" = some (.u64 (BitVec.ofNat 64 N)))
    (hM : st.locals "m" = some (.u64 (BitVec.ofNat 64 M))) (hJ : st.locals "jj" = some (.u64 (BitVec.ofNat 64 J)))
    (b1 : K < 2 ^ 61) (b2 : N < 2 ^ 61) (b3 : M < 2 ^ 61) (b4 : J < 2 ^ 61) :
    eval st row0E = some (.bool (decide (K + N < M + 2 * J))) := by
  simp only [row0E, DSL.lt_def', DSL.add_def, DSL.shl_def, DSL.v_def, DSL.ofNat_def]
  have h := ev_lt (ev_add (ev_var hK) (ev_var hN)) (ev_add (ev_var hM) (ev_shl (s := 1) (ev_var hJ) (by omega)))
    (by omega) (by omega)
  rw [h, show J * 2 ^ 1 = 2 * J by omega]

end

/-! ## The block loop -/

/-- Facts about the column being computed: `V` is column `j` with region
`T < i ≤ B`, and the next column is computed over `T < i ≤ Bx`. -/
structure PCtx (a b : List (BitVec 8)) (K j : Nat) (V : Nat → Int) (T B Bx : Nat) : Prop where
  C : ColP (a := a) (b := b) (K : Int) j V T B
  hj : j < b.length
  hBx : B ≤ Bx
  hBxm : Bx ≤ a.length
  hext : B < a.length → Rel a b K B j → B < Bx
  hle : ∀ i, V i ≤ i + j
  hbd : a.length + b.length < 2 ^ 60
  hpos : 0 < a.length

section
variable {a b : List (BitVec 8)} {K j : Nat} {V : Nat → Int} {T B Bx : Nat}

theorem PCtx.V_nonneg (P : PCtx a b K j V T B Bx) (i : Nat) (hi : i ≤ a.length) : 0 ≤ V i := by
  have := P.C.up i hi; simp only [D] at this; omega

theorem PCtx.W_bounds (P : PCtx a b K j V T B Bx) (i : Nat) (hi : i ≤ a.length) :
    0 ≤ colP a b V j T Bx i ∧ colP a b V j T Bx i ≤ i + (j + 1) := by
  have := (colP_ext (K : Int) j P.hj V T B Bx P.C P.hBx P.hBxm P.hext).1 i hi
  have := colP_le (a := a) (b := b) V j T Bx P.hle i
  simp only [D] at *; omega

theorem PCtx.dh (P : PCtx a b K j V T B Bx) (i : Nat) (hi : i ≤ Bx) :
    -1 ≤ colP a b V j T Bx i - V i ∧ colP a b V j T Bx i - V i ≤ 1 :=
  (colP_ext (K : Int) j P.hj V T B Bx P.C P.hBx P.hBxm P.hext).2.2.2.1 i hi

end

/-- What the block loop needs from its start state. -/
structure PScOK (a b : List (BitVec 8)) (nb : Nat) (PEQ : Buf) (j : Nat) (Sc : State) : Prop where
  base : Sc.locals "base" = some (.u64 (BitVec.ofNat 64 (((b[j]?.map BitVec.toNat).getD 0) * nb)))
  peq : Sc.arrs "peq" = some PEQ
  peqOK : PeqOK a nb PEQ
  nb_eq : nb = (a.length - 1) / 64 + 1

/-- Invariant of the block loop before block `q`: blocks `fb ≤ q' < q` hold the
new column `W`, blocks `q ≤ q' ≤ lb` still hold `V`. -/
def PBlk (a : List (BitVec 8)) (nb : Nat) (V W : Nat → Int) (fb lb : Nat) (Sc : State) (q : Nat)
    (st : State) : Prop :=
  (∀ y, y ∉ blkL → st.locals y = Sc.locals y) ∧
  (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → st.arrs y = Sc.arrs y) ∧
  st.locals "hp" = some (.u64 (bit0 64 (decide (W (64 * q) - V (64 * q) = 1)))) ∧
  st.locals "hn" = some (.u64 (bit0 64 (decide (W (64 * q) - V (64 * q) = -1)))) ∧
  ∃ PV MV SC, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ st.arrs "sc" = some SC ∧ BufsOK nb PV MV SC ∧
    ∀ q', fb ≤ q' → q' ≤ lb → BlkData a (if q' < q then W else V) PV MV SC q'

theorem blkL_not {y : String} (hz : y ∉ blkL) :
    y ≠ "k" ∧ y ≠ "hp" ∧ y ≠ "hn" ∧ y ∉ ["pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"] := by
  simp only [blkL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hz
  refine ⟨h1, h2, h3, ?_⟩
  simp [h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- One iteration of the block loop for a full block `fb ≤ q < lb`. -/
theorem prune_fullBlock_step {a b : List (BitVec 8)} {K j : Nat} {V : Nat → Int} {T B Bx : Nat}
    (P : PCtx a b K j V T B Bx) (nb : Nat) (PEQ : Buf) (Sc : State) (hSc : PScOK a b nb PEQ j Sc)
    (fb lb : Nat) (hT : T ≤ 64 * fb) (hlb : lb < nb) (hlbB : bB a lb ≤ Bx)
    (q : Nat) (hq1 : fb ≤ q) (hq2 : q < lb) (st : State) (hI : PBlk a nb V (colP a b V j T Bx) fb lb Sc q st) :
    ∃ st', exec pFullBlockStmt (st.setLocal "k" (.u64 (BitVec.ofNat 64 q))) = some st' ∧
      PBlk a nb V (colP a b V j T Bx) fb lb Sc (q + 1) st' := by
  obtain ⟨hL, hA, hhp, hhn, PV, MV, SC, hpv, hmv, hsc, ⟨hPVe, hMVe, hSCe, hPVs, hMVs, hSCs⟩, hblk⟩ := hI
  have hj := P.hj
  have hbd := P.hbd
  have hnbv := hSc.nb_eq
  have hnb : 256 * nb < 2 ^ 63 := by omega
  have hfull : 64 * (q + 1) < a.length := by omega
  have hbBq : bB a q = 64 * (q + 1) := by unfold bB; omega
  obtain ⟨x, y, hx, hy, henc, hscd⟩ := hblk q hq1 (by omega)
  simp only [Nat.lt_irrefl, ite_false] at henc hscd
  obtain ⟨hPe, hPs, hPd⟩ := hSc.peqOK
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc q (by omega)
  have hbase : st.locals "base" = some (.u64 (BitVec.ofNat 64 (b[j].toNat * nb))) := by
    rw [hL "base" (by simp [blkL]), hSc.base, base_val b j hj]
  have hidx := idx_lt hc (show q < nb by omega)
  have eidx : (BitVec.ofNat 64 (b[j].toNat * nb) + BitVec.ofNat 64 q).toNat = b[j].toNat * nb + q :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := enc_colP (K : Int) j hj V T B Bx P.C P.hBx P.hBxm P.hext q (by omega)
    (by unfold bB at hlbB ⊢; omega) x y eqv henc heqb
  obtain ⟨st1, hx1, hpv1, hmv1, hph1, hmh1, hloc1, harr1⟩ :=
    blockStmt_exec (st.setLocal "k" (.u64 (BitVec.ofNat 64 q))) "k" q (by omega) (by simp) PV MV PEQ x y eqv
      (BitVec.ofNat 64 (b[j].toNat * nb)) (decide (colP a b V j T Bx (64 * q) - V (64 * q) = 1))
      (decide (colP a b V j T Bx (64 * q) - V (64 * q) = -1)) (by simp) (by simp [hpv]) (by simp [hmv])
      (by simp [hA "peq" (by simp) (by simp) (by simp), hSc.peq])
      (by simp [hbase]) (by simp [hhp]) (by simp [hhn]) (by omega) (by omega) hPVe hMVe hx hy
      (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  generalize blockStep x y eqv _ _ = o at hbo hho hpv1 hmv1 hph1 hmh1
  have e63 : (BitVec.ofNat 64 63).toNat = 63 := rfl
  have hph63 := (hho 63 (by omega) (by omega)).1
  have hmh63 := (hho 63 (by omega) (by omega)).2
  rw [show 64 * q + 63 + 1 = 64 * (q + 1) by omega] at hph63 hmh63
  let W := colP a b V j T Bx
  let dq := W (64 * (q + 1)) - V (64 * (q + 1))
  let hpv' := bit0 64 (decide (dq = 1))
  let hnv' := bit0 64 (decide (dq = -1))
  have E2 : exec ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63)))) st1 =
      some (st1.setLocal "hp" (.u64 hpv')) := by
    apply exec_assign_of
    simp only [eval_bin, eval_var, eval_lit, hph1, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, ite_false, e63, Nat.reduceLT, ite_true, Option.map_some]
    rw [shr63_eq, hph63]
  let st2 := st1.setLocal "hp" (.u64 hpv')
  have E3 : exec ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63)))) st2 =
      some (st2.setLocal "hn" (.u64 hnv')) := by
    apply exec_assign_of
    simp only [st2, eval_bin, eval_var, eval_lit, State.setLocal_locals, String.reduceEq, ite_false, hmh1,
      Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, e63, Nat.reduceLT, ite_true,
      Option.map_some]
    rw [shr63_eq, hmh63]
  let st3 := st2.setLocal "hn" (.u64 hnv')
  -- the score of block q
  have hsc3 : st3.arrs "sc" = some SC := by
    simp only [st3, st2, State.setLocal_arrs]; rw [harr1 "sc" (by simp) (by simp)]; simpa using hsc
  have hVn := P.V_nonneg (64 * (q + 1)) (by omega)
  have hWb := P.W_bounds (64 * (q + 1)) (by omega)
  have hdq := P.dh (64 * (q + 1)) (by unfold bB at hlbB; omega)
  have hVle := P.hle (64 * (q + 1))
  have eq_sc : BitVec.ofNat 64 (V (64 * (q + 1))).toNat + hpv' - hnv' =
      BitVec.ofNat 64 (W (64 * (q + 1))).toNat := by
    have := score_upd (V (64 * (q + 1))) dq hVn hdq (by simp only [dq, W]; omega) (by omega)
    rw [this]; congr 2; simp only [dq, W]; omega
  have ek : (BitVec.ofNat 64 q).toNat = q := toNat_ofNat64 (by omega)
  have E4 : exec (DSL.st "sc" (DSL.v "k") ((DSL.ld "sc" (DSL.v "k") + DSL.v "hp") - DSL.v "hn")) st3 =
      some (st3.setArr "sc" (SC.write q (.u64 (BitVec.ofNat 64 (W (64 * (q + 1))).toNat)))) := by
    have hk3 : st3.locals "k" = some (.u64 (BitVec.ofNat 64 q)) := by
      simp only [st3, st2, State.setLocal_locals, String.reduceEq, ite_false]
      rw [hloc1 "k" (by simp)]; simp
    have hld : eval st3 (.load "sc" (.var "k")) = some (.u64 (BitVec.ofNat 64 (V (64 * (q + 1))).toNat)) := by
      simp only [eval_load_eq, hsc3, eval_var, hk3, Option.bind_some, ek]
      rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h), hscd, hbBq]
    have hhp3 : st3.locals "hp" = some (.u64 hpv') := by simp [st3, st2]
    have hhn3 : st3.locals "hn" = some (.u64 hnv') := by simp [st3]
    have he : eval st3 ((DSL.ld "sc" (DSL.v "k") + DSL.v "hp") - DSL.v "hn") =
        some (.u64 (BitVec.ofNat 64 (W (64 * (q + 1))).toNat)) := by
      simp only [DSL.sub_def, DSL.add_def, DSL.v_def, DSL.ld_def, eval_bin, hld, eval_var, hhp3, hhn3,
        Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, ite_false, Option.map_some]
      rw [eq_sc]
    have := exec_store_of (iv := BitVec.ofNat 64 q) (i := .var "k") hsc3 (ev_var hk3) he
      (by rw [ek]; omega) (by simp [Val.ty, hSCe])
    rw [ek] at this; exact this
  refine ⟨st3.setArr "sc" (SC.write q (.u64 (BitVec.ofNat 64 (W (64 * (q + 1))).toNat))), ?_, ?_⟩
  · show exec (.seq (.seq (blockStmt (.var "k")) (.seq ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63))))
      ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63)))))) _) _ = _
    have hfb : exec (.seq (blockStmt (.var "k")) (.seq ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63))))
      ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63)))))) (st.setLocal "k" (.u64 (BitVec.ofNat 64 q)))
        = some st3 := by rw [exec_seq_of hx1, exec_seq_of E2, E3]
    rw [exec_seq_of hfb]; exact E4
  · refine ⟨fun z hz => ?_, fun z h1 h2 h3 => ?_, by simp [st3, st2, hpv', dq, W], by simp [st3, hnv', dq, W],
      PV.write q (.u64 o.pv), MV.write q (.u64 o.mv), SC.write q (.u64 (BitVec.ofNat 64 (W (64 * (q + 1))).toNat)),
      ?_, ?_, by simp, ⟨by simpa using hPVe, by simpa using hMVe, by simpa using hSCe, by simpa using hPVs,
        by simpa using hMVs, by simpa using hSCs⟩, ?_⟩
    · obtain ⟨n1, n2, n3, n4⟩ := blkL_not hz
      simp only [State.setLocal_locals, State.setArr_locals, st3, st2, n2, n3, ite_false]
      rw [hloc1 z n4]; simp only [State.setLocal_locals, n1, ite_false]; exact hL z hz
    · simp only [State.setArr_arrs, h3, ite_false, st3, st2, State.setLocal_arrs]
      rw [harr1 z h1 h2]; simp only [State.setLocal_arrs]; exact hA z h1 h2 h3
    · simp only [State.setArr_arrs, String.reduceEq, ite_false, st3, st2, State.setLocal_arrs]; simpa using hpv1
    · simp only [State.setArr_arrs, String.reduceEq, ite_false, st3, st2, State.setLocal_arrs]; simpa using hmv1
    · intro qq hqq1 hqq2
      by_cases hqq : qq = q
      · subst hqq
        refine ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo, ?_⟩
        simp [hbBq, W]
      · obtain ⟨x', y', hx', hy', henc', hs'⟩ := hblk qq hqq1 hqq2
        have : (qq < q + 1) ↔ (qq < q) := by omega
        refine ⟨x', y', by simp [hqq, hx'], by simp [hqq, hy'], by simpa [this] using henc', ?_⟩
        simp only [Buf.write_data, hqq, ite_false]
        simpa [this] using hs'

/-! ## The end of a column: dropping blocks and the failure test -/

section
open DSL

/-- The last four statements of a pruned column. -/
def tailL : List Stmt := [
  "bl" ::= blkB (v "lb"),
  when (land (v "fb" <ᵤ v "lb") (irrelE (ld "sc" (v "lb")) (v "bl") (v "lb" <<< (6 : Expr)))) ("lb" ::= v "lb" - 1),
  when (land (land (v "fb" <ᵤ v "lb") (irrelE (ld "sc" (v "fb")) ((v "fb" + 1) <<< (6 : Expr)) (v "fb" <<< (6 : Expr))))
      (lor (0 <ᵤ v "fb") row0E)) ("fb" ::= v "fb" + 1),
  when (land (land (v "fb" =ᵤ v "lb") (irrelE (ld "sc" (v "fb")) (blkB (v "fb")) (v "fb" <<< (6 : Expr))))
      (lor (0 <ᵤ v "fb") row0E)) ("ok" ::= 0)
]

def tailStmt : Stmt := Stmt.block tailL

end

/-- Numeric locals that are fixed during a column. -/
structure PLoc (st : State) (M N NB K J : Nat) : Prop where
  m : st.locals "m" = some (.u64 (BitVec.ofNat 64 M))
  n : st.locals "n" = some (.u64 (BitVec.ofNat 64 N))
  nb : st.locals "nb" = some (.u64 (BitVec.ofNat 64 NB))
  kt : st.locals "kt" = some (.u64 (BitVec.ofNat 64 K))
  jj : st.locals "jj" = some (.u64 (BitVec.ofNat 64 J))

theorem PLoc.setLocal {st : State} {M N NB K J : Nat} (h : PLoc st M N NB K J) (y : String) (v : Val)
    (hy : y ∉ ["m", "n", "nb", "kt", "jj"]) : PLoc (st.setLocal y v) M N NB K J := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  exact ⟨by simp [Ne.symm h1, h.m], by simp [Ne.symm h2, h.n], by simp [Ne.symm h3, h.nb],
    by simp [Ne.symm h4, h.kt], by simp [Ne.symm h5, h.jj]⟩

/-- Loading a score: `sc[q] = W (bB q)`. -/
theorem ev_ld_sc {st : State} {e : Expr} {SC : Buf} {q : Nat} {s : Nat} (hsc : st.arrs "sc" = some SC)
    (he : eval st e = some (.u64 (BitVec.ofNat 64 q))) (hq : q < SC.size) (hq64 : q < 2 ^ 64)
    (hd : SC.data q = some (.u64 (BitVec.ofNat 64 s))) :
    eval st (.load "sc" e) = some (.u64 (BitVec.ofNat 64 s)) := by
  simp only [eval_load_eq, hsc, he, Option.bind_some, toNat_ofNat64 hq64]
  rw [ite_eq_left_iff.mpr (fun h => absurd hq h), hd]

theorem prune_tail {a b : List (BitVec 8)} {K j : Nat} {V : Nat → Int} {T B Bx : Nat}
    (P : PCtx a b K j V T B Bx) (S : State) (hK : K < 2 ^ 61)
    (hL : PLoc S a.length b.length ((a.length - 1) / 64 + 1) K (j + 1))
    (fb lbx : Nat) (hfb : S.locals "fb" = some (.u64 (BitVec.ofNat 64 fb)))
    (hlb : S.locals "lb" = some (.u64 (BitVec.ofNat 64 lbx))) (hT : T = 64 * fb) (hBxe : Bx = bB a lbx)
    (hfl : fb ≤ lbx) (hlbx : lbx < (a.length - 1) / 64 + 1) (SC : Buf) (hsc : S.arrs "sc" = some SC)
    (hSCs : (a.length - 1) / 64 + 1 ≤ SC.size)
    (hdata : ∀ q, fb ≤ q → q ≤ lbx → SC.data q = some (.u64 (BitVec.ofNat 64 (colP a b V j T Bx (bB a q)).toNat))) :
    ∃ S', exec tailStmt S = some S' ∧ (∀ y, y ∉ ["bl", "lb", "fb", "ok"] → S'.locals y = S.locals y) ∧
      S'.arrs = S.arrs ∧
      ∃ fb' lb', S'.locals "fb" = some (.u64 (BitVec.ofNat 64 fb')) ∧
        S'.locals "lb" = some (.u64 (BitVec.ofNat 64 lb')) ∧ fb ≤ fb' ∧ fb' ≤ lb' ∧ lb' ≤ lbx ∧
        ColP (a := a) (b := b) (K : Int) (j + 1) (colP a b V j T (bB a lb')) (64 * fb') (bB a lb') ∧
        ((S'.locals "ok" = S.locals "ok") ∨
         (S'.locals "ok" = some (.u64 (BitVec.ofNat 64 0)) ∧ K < editDist a b)) := by
  have hj := P.hj
  have hbd := P.hbd
  have hpos := P.hpos
  have C := P.C
  obtain ⟨_, _, hex, _, hdv⟩ := colP_ext (K : Int) j hj V T B Bx C P.hBx P.hBxm P.hext
  have hdv' : ∀ i, i < a.length → colP a b V j T Bx (i + 1) - colP a b V j T Bx i ≤ 1 :=
    fun i hi => (hdv i hi).2
  have hWb := P.W_bounds
  have hbBle : ∀ q, bB a q ≤ a.length := fun q => by unfold bB; omega
  have hbBfull : ∀ q, q + 1 < (a.length - 1) / 64 + 1 → bB a q = 64 * (q + 1) := fun q hq => by unfold bB; omega
  have hsv : ∀ q, fb ≤ q → q ≤ lbx →
      ((colP a b V j T Bx (bB a q)).toNat : Int) = colP a b V j T Bx (bB a q) ∧
      (colP a b V j T Bx (bB a q)).toNat < 2 ^ 61 := by
    intro q _ _
    obtain ⟨h1, h2⟩ := hWb (bB a q) (hbBle q)
    have h3 := hbBle q
    constructor
    · exact Int.toNat_of_nonneg h1
    · have : colP a b V j T Bx (bB a q) < 2 ^ 61 := by omega
      omega
  -- `bl`
  let S1 := S.setLocal "bl" (.u64 (BitVec.ofNat 64 (bB a lbx)))
  have E1 : exec ("bl" ::= blkB (DSL.v "lb")) S = some S1 := by
    apply exec_assign_of
    exact ev_blkB (ev_var hlb) hL.m (by omega) (by omega)
  have hL1 : PLoc S1 a.length b.length ((a.length - 1) / 64 + 1) K (j + 1) := hL.setLocal "bl" _ (by simp)
  have hsc1 : S1.arrs "sc" = some SC := by simp [S1, hsc]
  have hbl1 : S1.locals "bl" = some (.u64 (BitVec.ofNat 64 (bB a lbx))) := by simp [S1]
  have hlb1 : S1.locals "lb" = some (.u64 (BitVec.ofNat 64 lbx)) := by simp [S1, hlb]
  have hfb1 : S1.locals "fb" = some (.u64 (BitVec.ofNat 64 fb)) := by simp [S1, hfb]
  -- dropping the last block
  obtain ⟨S2, lb', E2, hl2, hL2f, hA2, hlb'1, hlb'2, hdropB⟩ : ∃ S2 lb',
      exec (DSL.when (land (DSL.v "fb" <ᵤ DSL.v "lb") (irrelE (DSL.ld "sc" (DSL.v "lb")) (DSL.v "bl")
        (DSL.v "lb" <<< (6 : Expr)))) ("lb" ::= DSL.v "lb" - 1)) S1 = some S2 ∧
      S2.locals "lb" = some (.u64 (BitVec.ofNat 64 lb')) ∧ (∀ y, y ≠ "lb" → S2.locals y = S1.locals y) ∧
      S2.arrs = S1.arrs ∧ fb ≤ lb' ∧ lb' ≤ lbx ∧
      (∀ i, bB a lb' < i → i ≤ bB a lbx → ¬ Rel a b K i (j + 1)) := by
    have hs := hsv lbx hfl (Nat.le_refl _)
    have hld := ev_ld_sc (e := .var "lb") hsc1 (ev_var hlb1) (by omega) (by omega)
      (hdata lbx hfl (Nat.le_refl _))
    have hlo := ev_shl (s := 6) (st := S1) (ev_var hlb1) (by omega)
    have hc := ev_land (ev_lt (st := S1) (ev_var hfb1) (ev_var hlb1) (by omega)
      (by omega)) (ev_irrel hL1.kt hL1.n hL1.m hL1.jj hld (ev_var hbl1) hlo hK (by omega) (by omega)
        (by omega) hs.2 (by have := hbBle lbx; omega) (by omega))
    simp only [DSL.when_def, DSL.lt_def', DSL.v_def, DSL.ld_def, DSL.shl_def, DSL.ofNat_def,
      DSL.sub_def] at hc ⊢
    by_cases hd : fb < lbx ∧ (K + bB a lbx + b.length < (colP a b V j T Bx (bB a lbx)).toNat + a.length + (j + 1) ∨
        K + bB a lbx + a.length + (j + 1) < (colP a b V j T Bx (bB a lbx)).toNat + 2 * (lbx * 2 ^ 6) + 2 + b.length)
    · refine ⟨S1.setLocal "lb" (.u64 (BitVec.ofNat 64 (lbx - 1))), lbx - 1, ?_, by simp, fun y hy => by simp [hy],
        by simp, by omega, by omega, ?_⟩
      · rw [exec_ite_true (by rw [hc]; simp [hd.1, hd.2])]
        exact exec_assign_of (ev_sub (ev_var hlb1) (ev_lit S1 1) (by omega) (by omega))
      · intro i h1 h2
        have hB' : bB a (lbx - 1) = 64 * lbx := by
          rw [hbBfull (lbx - 1) (by omega)]; congr 1; omega
        rcases hd.2 with t | t
        · exact irrel_hi (K : Int) (j + 1) _ hdv' hex (bB a lbx) (hbBle lbx) (by omega) i h2
        · exact irrel_lo (K : Int) (j + 1) _ hdv' hex (64 * lbx) (bB a lbx) (hbBle lbx) (by omega) i (by omega) h2
    · refine ⟨S1, lbx, ?_, by simp [S1, hlb], fun _ _ => rfl, rfl, hfl, Nat.le_refl _, fun i h1 h2 => absurd h2 (by omega)⟩
      rw [exec_ite_false (by rw [hc]; simp only [Option.some.injEq, Val.bool.injEq]; simp only [Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.or_eq_false_iff]; omega)]
      rfl
  have hL2 : PLoc S2 a.length b.length ((a.length - 1) / 64 + 1) K (j + 1) :=
    ⟨by rw [hL2f "m" (by simp)]; exact hL1.m, by rw [hL2f "n" (by simp)]; exact hL1.n,
      by rw [hL2f "nb" (by simp)]; exact hL1.nb, by rw [hL2f "kt" (by simp)]; exact hL1.kt,
      by rw [hL2f "jj" (by simp)]; exact hL1.jj⟩
  have hfb2 : S2.locals "fb" = some (.u64 (BitVec.ofNat 64 fb)) := by rw [hL2f "fb" (by simp)]; simp [S1, hfb]
  have hsc2 : S2.arrs "sc" = some SC := by rw [hA2]; exact hsc1
  -- dropping the first block
  have hTnot : 1 ≤ 64 * fb → ¬ Rel a b K 0 (j + 1) := by
    intro h hr
    rcases pred_rel a b K 0 j (by omega) hj hr with h' | ⟨h', _⟩
    · exact C.top0 (by omega) h'
    · omega
  obtain ⟨S3, fb', E3, hf3, hL3f, hA3, hfb'1, hfb'2, hdropT, htop0⟩ : ∃ S3 fb',
      exec (DSL.when (land (land (DSL.v "fb" <ᵤ DSL.v "lb") (irrelE (DSL.ld "sc" (DSL.v "fb"))
        ((DSL.v "fb" + 1) <<< (6 : Expr)) (DSL.v "fb" <<< (6 : Expr)))) (lor (0 <ᵤ DSL.v "fb") row0E))
        ("fb" ::= DSL.v "fb" + 1)) S2 = some S3 ∧
      S3.locals "fb" = some (.u64 (BitVec.ofNat 64 fb')) ∧ (∀ y, y ≠ "fb" → S3.locals y = S2.locals y) ∧
      S3.arrs = S2.arrs ∧ fb ≤ fb' ∧ fb' ≤ lb' ∧
      (∀ i, 1 ≤ i → T < i → i ≤ 64 * fb' → ¬ Rel a b K i (j + 1)) ∧
      (1 ≤ 64 * fb' → ¬ Rel a b K 0 (j + 1)) := by
    have hs := hsv fb (Nat.le_refl _) hfl
    by_cases hfl' : fb < lb'
    · have hbf : bB a fb = 64 * (fb + 1) := hbBfull fb (by omega)
      have hld := ev_ld_sc (e := .var "fb") hsc2 (ev_var hfb2) (by omega) (by omega) (hdata fb (Nat.le_refl _) hfl)
      have hhi := ev_shl (s := 6) (ev_add (st := S2) (ev_var hfb2) (ev_lit S2 1)) (by omega)
      have hlo := ev_shl (s := 6) (st := S2) (ev_var hfb2) (by omega)
      have hc := ev_land (ev_land (ev_lt (st := S2) (ev_var hfb2) (ev_var hl2) (by omega) (by omega))
        (ev_irrel hL2.kt hL2.n hL2.m hL2.jj hld hhi hlo hK (by omega) (by omega) (by omega) hs.2 (by omega) (by omega)))
        (ev_lor (ev_lt (ev_lit S2 0) (ev_var hfb2) (by omega) (by omega))
          (ev_row0 hL2.kt hL2.n hL2.m hL2.jj hK (by omega) (by omega) (by omega)))
      simp only [DSL.when_def, DSL.lt_def', DSL.v_def, DSL.ld_def, DSL.shl_def,
        DSL.add_def, DSL.ofNat_def] at hc ⊢
      rw [hbf] at hc
      by_cases hd : (K + (fb + 1) * 2 ^ 6 + b.length < (colP a b V j T Bx (64 * (fb + 1))).toNat + a.length + (j + 1) ∨
          K + (fb + 1) * 2 ^ 6 + a.length + (j + 1) < (colP a b V j T Bx (64 * (fb + 1))).toNat + 2 * (fb * 2 ^ 6) + 2 +
            b.length) ∧ (0 < fb ∨ K + b.length < a.length + 2 * (j + 1))
      · refine ⟨S2.setLocal "fb" (.u64 (BitVec.ofNat 64 (fb + 1))), fb + 1, ?_, by simp, fun y hy => by simp [hy],
          by simp, by omega, by omega, ?_, ?_⟩
        · rw [exec_ite_true (by rw [hc]; simp [hfl', hd.1, hd.2])]
          exact exec_assign_of (ev_add (ev_var hfb2) (ev_lit S2 1))
        · intro i h1 h2 h3
          rw [hbf] at hs
          rcases hd.1 with t | t
          · exact irrel_hi (K : Int) (j + 1) _ hdv' hex (64 * (fb + 1)) (by omega) (by omega) i h3
          · exact irrel_lo (K : Int) (j + 1) _ hdv' hex (64 * fb) (64 * (fb + 1)) (by omega) (by omega) i
              (by omega) h3
        · intro _
          rcases hd.2 with h | h
          · exact hTnot (by omega)
          · exact irrel_row0 (K : Int) (j + 1) (by omega) (by omega)
      · refine ⟨S2, fb, ?_, hfb2, fun _ _ => rfl, rfl, Nat.le_refl _, by omega, fun i _ h2 h3 => by omega, hTnot⟩
        rw [exec_ite_false (by rw [hc]; simp only [Option.some.injEq, Val.bool.injEq]; simp only [Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Bool.or_eq_false_iff]; omega)]
        rfl
    · have hld := ev_ld_sc (e := .var "fb") hsc2 (ev_var hfb2) (by omega) (by omega) (hdata fb (Nat.le_refl _) hfl)
      have hc := ev_land (st := S2) (ev_land (ev_lt (st := S2) (ev_var hfb2) (ev_var hl2) (by omega) (by omega))
        (ev_irrel hL2.kt hL2.n hL2.m hL2.jj hld (ev_shl (s := 6) (ev_add (st := S2) (ev_var hfb2) (ev_lit S2 1)) (by omega))
          (ev_shl (s := 6) (st := S2) (ev_var hfb2) (by omega)) hK (by omega) (by omega) (by omega) hs.2 (by omega)
          (by omega)))
        (ev_lor (ev_lt (ev_lit S2 0) (ev_var hfb2) (by omega) (by omega))
          (ev_row0 hL2.kt hL2.n hL2.m hL2.jj hK (by omega) (by omega) (by omega)))
      simp only [DSL.when_def, DSL.lt_def', DSL.v_def, DSL.ld_def, DSL.shl_def,
        DSL.add_def, DSL.ofNat_def] at hc ⊢
      refine ⟨S2, fb, ?_, hfb2, fun _ _ => rfl, rfl, Nat.le_refl _, by omega, fun i _ h2 h3 => by omega, hTnot⟩
      rw [exec_ite_false (by rw [hc]; simp [hfl'])]
      rfl
  -- the new column invariant
  have hlb'n : lb' < (a.length - 1) / 64 + 1 := by omega
  have hTB' : 64 * fb' ≤ bB a lb' := by unfold bB; omega
  have CP : ColP (a := a) (b := b) (K : Int) (j + 1) (colP a b V j T (bB a lb')) (64 * fb') (bB a lb') :=
    colP_step (K : Int) j hj V T B Bx (64 * fb') (bB a lb') C P.hBx P.hBxm P.hext
      (by rw [hBxe]; unfold bB; omega) (by omega) hTB'
      (fun i h1 h2 => hdropB i h1 (by rw [← hBxe]; exact h2)) (fun i h1 h2 h3 => hdropT i h1 h2 h3) htop0
  have hL3 : PLoc S3 a.length b.length ((a.length - 1) / 64 + 1) K (j + 1) :=
    ⟨by rw [hL3f "m" (by simp)]; exact hL2.m, by rw [hL3f "n" (by simp)]; exact hL2.n,
      by rw [hL3f "nb" (by simp)]; exact hL2.nb, by rw [hL3f "kt" (by simp)]; exact hL2.kt,
      by rw [hL3f "jj" (by simp)]; exact hL2.jj⟩
  have hl3 : S3.locals "lb" = some (.u64 (BitVec.ofNat 64 lb')) := by rw [hL3f "lb" (by simp)]; exact hl2
  have hsc3 : S3.arrs "sc" = some SC := by rw [hA3]; exact hsc2
  -- the failure test
  have hs := hsv fb' hfb'1 (by omega)
  have hld := ev_ld_sc (e := .var "fb") hsc3 (ev_var hf3) (by omega) (by omega) (hdata fb' hfb'1 (by omega))
  have hc := ev_land (st := S3) (ev_land (ev_eq (st := S3) (ev_var hf3) (ev_var hl3) (by omega) (by omega))
    (ev_irrel hL3.kt hL3.n hL3.m hL3.jj hld (ev_blkB (ev_var hf3) hL3.m (by omega) (by omega))
      (ev_shl (s := 6) (st := S3) (ev_var hf3) (by omega)) hK (by omega) (by omega) (by omega) hs.2
      (by omega) (by omega)))
    (ev_lor (ev_lt (ev_lit S3 0) (ev_var hf3) (by omega) (by omega))
      (ev_row0 hL3.kt hL3.n hL3.m hL3.jj hK (by omega) (by omega) (by omega)))
  have hfin : exec tailStmt S = exec (DSL.when (land (land (DSL.v "fb" =ᵤ DSL.v "lb") (irrelE (DSL.ld "sc" (DSL.v "fb"))
      (blkB (DSL.v "fb")) (DSL.v "fb" <<< (6 : Expr)))) (lor (0 <ᵤ DSL.v "fb") row0E)) ("ok" ::= 0)) S3 := by
    simp only [tailStmt, tailL, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3]
  simp only [DSL.when_def, DSL.lt_def', DSL.eq_def', DSL.v_def, DSL.ld_def, DSL.shl_def,
    DSL.ofNat_def] at hc hfin
  have hbBm : min (64 * (fb' + 1)) a.length = bB a fb' := rfl
  rw [hbBm] at hc
  have hframe : ∀ y, y ∉ ["bl", "lb", "fb", "ok"] → S3.locals y = S.locals y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [hL3f y hy.2.2.1, hL2f y hy.2.1]; simp [S1, hy.1]
  have harr : S3.arrs = S.arrs := by rw [hA3, hA2]; rfl
  by_cases hd : fb' = lb' ∧ (K + bB a fb' + b.length < (colP a b V j T Bx (bB a fb')).toNat + a.length + (j + 1) ∨
      K + bB a fb' + a.length + (j + 1) < (colP a b V j T Bx (bB a fb')).toNat + 2 * (fb' * 2 ^ 6) + 2 + b.length) ∧
      (0 < fb' ∨ K + b.length < a.length + 2 * (j + 1))
  · -- no relevant cell is left in column j+1
    have hfar : (K : Int) < D a b a.length b.length := by
      apply no_rel_far a b (K : Int) (j + 1) (by omega)
      intro i hi hr
      by_cases h0 : i = 0
      · subst h0
        rcases hd.2.2 with h | h
        · exact CP.top0 (by omega) hr
        · exact irrel_row0 (K : Int) (j + 1) (by omega) (by omega) hr
      · have hreg := CP.reg i (by omega) hi hr
        rw [← hd.1] at hreg
        have hs' := hsv fb' hfb'1 (by omega)
        rcases hd.2.1 with t | t
        · exact irrel_hi (K : Int) (j + 1) _ hdv' hex (bB a fb') (hbBle fb') (by omega) i hreg.2 hr
        · exact irrel_lo (K : Int) (j + 1) _ hdv' hex (64 * fb') (bB a fb') (hbBle fb') (by omega) i hreg.1
            hreg.2 hr
    have hD : D a b a.length b.length = (editDist a b : Int) := by simp [D, dpMat_full]
    refine ⟨S3.setLocal "ok" (.u64 (BitVec.ofNat 64 0)), ?_, fun y hy => ?_, by simp [harr], fb', lb',
      by simp [hf3], by simp [hl3], hfb'1, hfb'2, hlb'2, CP, Or.inr ⟨by simp, by omega⟩⟩
    · rw [hfin, exec_ite_true (by
        rw [hc]; simp only [Option.some.injEq, Val.bool.injEq, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
        omega)]
      exact exec_assign_of rfl
    · have : y ≠ "ok" := fun h => hy (by simp [h])
      simp [this, hframe y hy]
  · refine ⟨S3, ?_, hframe, harr, fb', lb', hf3, hl3, hfb'1, hfb'2, hlb'2, CP, Or.inl ?_⟩
    · rw [hfin, exec_ite_false (by rw [hc]; simp only [Option.some.injEq, Val.bool.injEq]; simp only [Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.or_eq_false_iff]; omega)]
      rfl
    · rw [hL3f "ok" (by simp), hL2f "ok" (by simp)]; simp [S1]


/-! ## The last block of a column -/

theorem exec_block_append (l1 l2 : List Stmt) (st : State) :
    exec (Stmt.block (l1 ++ l2)) st = (exec (Stmt.block l1) st).bind (exec (Stmt.block l2)) := by
  induction l1 generalizing st with
  | nil => simp
  | cons s rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil =>
        simp only [List.append_nil, Stmt.block_one, Stmt.block_nil]
        cases exec s st <;> rfl
      | cons t tt => simp [Stmt.block_cons₂]
    | cons r rr =>
      rw [List.cons_append, List.cons_append, Stmt.block_cons₂, Stmt.block_cons₂, exec_seq, exec_seq,
        ← List.cons_append]
      cases exec s st with
      | none => rfl
      | some st' => exact ih st'

section
open DSL

/-- Bit `s` of a word, as `(x >> sb) & 1`. -/
theorem ev_bit {st : State} {x : String} {w : BitVec 64} {s : Nat} (hx : st.locals x = some (.u64 w))
    (hs : st.locals "sb" = some (.u64 (BitVec.ofNat 64 s))) (hs64 : s < 64) :
    eval st ((v x >>> v "sb") &&& (1 : Expr)) = some (.u64 (bit0 64 (w.getLsbD s))) := by
  have es : (BitVec.ofNat 64 s).toNat = s := toNat_ofNat64 (by omega)
  simp only [DSL.and_def, DSL.shr_def, DSL.v_def, DSL.ofNat_def, eval_bin, eval_var, eval_lit, hx, hs,
    Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, ite_false, es, hs64, ite_true,
    Option.map_some]
  rw [← shr_and_one]

/-- The statements of a column after the block loop, up to the extension. -/
def lastL : List Stmt := [
  blockStmt (v "lb"),
  "sb" ::= (v "bl" - 1) - (v "lb" <<< (6 : Expr)),
  st "sc" (v "lb") ((ld "sc" (v "lb") + ((v "ph" >>> v "sb") &&& 1)) - ((v "mh" >>> v "sb") &&& 1)),
  "hp" ::= v "ph" >>> 63,
  "hn" ::= v "mh" >>> 63
]

end

theorem prune_last {a b : List (BitVec 8)} {K j : Nat} {V : Nat → Int} {T B Bx : Nat}
    (P : PCtx a b K j V T B Bx) (nb : Nat) (PEQ : Buf) (Sc : State) (hSc : PScOK a b nb PEQ j Sc)
    (fb L : Nat) (hT : T ≤ 64 * fb) (hfl : fb ≤ L) (hL : L < nb) (hLB : bB a L ≤ Bx)
    (hlbv : Sc.locals "lb" = some (.u64 (BitVec.ofNat 64 L)))
    (hblv : Sc.locals "bl" = some (.u64 (BitVec.ofNat 64 (bB a L))))
    (S : State) (hI : PBlk a nb V (colP a b V j T Bx) fb L Sc L S) :
    ∃ S', exec (Stmt.block lastL) S = some S' ∧
      (∀ y, y ∉ blkL → y ≠ "sb" → S'.locals y = Sc.locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → S'.arrs y = Sc.arrs y) ∧
      (64 * (L + 1) < a.length →
        S'.locals "hp" = some (.u64 (bit0 64 (decide (colP a b V j T Bx (64 * (L + 1)) - V (64 * (L + 1)) = 1)))) ∧
        S'.locals "hn" = some (.u64 (bit0 64 (decide (colP a b V j T Bx (64 * (L + 1)) - V (64 * (L + 1)) = -1))))) ∧
      ∃ PV MV SC, S'.arrs "pv" = some PV ∧ S'.arrs "mv" = some MV ∧ S'.arrs "sc" = some SC ∧ BufsOK nb PV MV SC ∧
        ∀ q, fb ≤ q → q ≤ L → BlkData a (colP a b V j T Bx) PV MV SC q := by
  obtain ⟨hLc, hA, hhp, hhn, PV, MV, SC, hpv, hmv, hsc, ⟨hPVe, hMVe, hSCe, hPVs, hMVs, hSCs⟩, hblk⟩ := hI
  have hj := P.hj
  have hbd := P.hbd
  have hnbv := hSc.nb_eq
  have hpos := P.hpos
  have hnb : 256 * nb < 2 ^ 63 := by omega
  have h64L : 64 * L < a.length := by omega
  have hbBL : 64 * L < bB a L ∧ bB a L ≤ 64 * L + 64 ∧ bB a L ≤ a.length := by unfold bB; omega
  obtain ⟨x, y, hx, hy, henc, hscd⟩ := hblk L hfl (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ite_false] at henc hscd
  obtain ⟨hPe, hPs, hPd⟩ := hSc.peqOK
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc L hL
  have hbase : S.locals "base" = some (.u64 (BitVec.ofNat 64 (b[j].toNat * nb))) := by
    rw [hLc "base" (by simp [blkL]), hSc.base, base_val b j hj]
  have hidx := idx_lt hc hL
  have eidx : (BitVec.ofNat 64 (b[j].toNat * nb) + BitVec.ofNat 64 L).toNat = b[j].toNat * nb + L :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := enc_colP (K : Int) j hj V T B Bx P.C P.hBx P.hBxm P.hext L (by omega) hLB x y eqv henc heqb
  have hlbS : S.locals "lb" = some (.u64 (BitVec.ofNat 64 L)) := by rw [hLc "lb" (by simp [blkL])]; exact hlbv
  obtain ⟨S1, hx1, hpv1, hmv1, hph1, hmh1, hloc1, harr1⟩ :=
    blockStmt_exec S "lb" L (by omega) (by simp) PV MV PEQ x y eqv
      (BitVec.ofNat 64 (b[j].toNat * nb)) (decide (colP a b V j T Bx (64 * L) - V (64 * L) = 1))
      (decide (colP a b V j T Bx (64 * L) - V (64 * L) = -1)) hlbS hpv hmv
      (by rw [hA "peq" (by simp) (by simp) (by simp)]; exact hSc.peq)
      hbase hhp hhn (by omega) (by omega) hPVe hMVe hx hy
      (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  generalize blockStep x y eqv _ _ = o at hbo hho hpv1 hmv1 hph1 hmh1
  let W := colP a b V j T Bx
  have hL1 : ∀ z, z ∉ blkL → S1.locals z = Sc.locals z := by
    intro z hz
    rw [hloc1 z (blkL_not hz).2.2.2]; exact hLc z hz
  -- `sb`
  let sb := bB a L - 1 - 64 * L
  have hsb : 64 * L + sb + 1 = bB a L := by omega
  have hsb64 : sb < 64 := by omega
  have E1 : exec ("sb" ::= (DSL.v "bl" - 1) - (DSL.v "lb" <<< (6 : Expr))) S1 =
      some (S1.setLocal "sb" (.u64 (BitVec.ofNat 64 sb))) := by
    apply exec_assign_of
    have h1 := ev_sub (ev_var (by rw [hL1 "bl" (by simp [blkL])]; exact hblv)) (ev_lit S1 1) (by omega) (by omega)
    have h2 := ev_shl (s := 6) (ev_var (by rw [hL1 "lb" (by simp [blkL])]; exact hlbv)) (by omega)
    rw [show L * 2 ^ 6 = 64 * L by omega] at h2
    simp only [DSL.sub_def, DSL.shl_def, DSL.v_def, DSL.ofNat_def]
    exact Eq.trans (ev_sub h1 h2 (by omega) (by omega)) rfl
  let S2 := S1.setLocal "sb" (.u64 (BitVec.ofNat 64 sb))
  -- the score of block L
  have hphl := (hho sb hsb64 (by omega)).1
  have hmhl := (hho sb hsb64 (by omega)).2
  rw [hsb] at hphl hmhl
  have hsc2 : S2.arrs "sc" = some SC := by
    simp only [S2, State.setLocal_arrs]; rw [harr1 "sc" (by simp) (by simp)]; exact hsc
  have hlb2 : S2.locals "lb" = some (.u64 (BitVec.ofNat 64 L)) := by
    simp only [S2, State.setLocal_locals, String.reduceEq, ite_false]; rw [hL1 "lb" (by simp [blkL])]; exact hlbv
  have hVn := P.V_nonneg (bB a L) hbBL.2.2
  have hWb := P.W_bounds (bB a L) hbBL.2.2
  have hdq := P.dh (bB a L) hLB
  have hVle := P.hle (bB a L)
  have hld := ev_ld_sc (e := .var "lb") hsc2 (ev_var hlb2) (by omega) (by omega) hscd
  have hb1 := ev_bit (st := S2) (x := "ph") (w := o.ph) (s := sb) (by simp [S2, hph1]) (by simp [S2]) hsb64
  have hb2 := ev_bit (st := S2) (x := "mh") (w := o.mh) (s := sb) (by simp [S2, hmh1]) (by simp [S2]) hsb64
  have E2 : exec (DSL.st "sc" (DSL.v "lb") ((DSL.ld "sc" (DSL.v "lb") + ((DSL.v "ph" >>> DSL.v "sb") &&& (1 : Expr))) -
      ((DSL.v "mh" >>> DSL.v "sb") &&& (1 : Expr)))) S2 =
      some (S2.setArr "sc" (SC.write L (.u64 (BitVec.ofNat 64 (W (bB a L)).toNat)))) := by
    have he : eval S2 ((DSL.ld "sc" (DSL.v "lb") + ((DSL.v "ph" >>> DSL.v "sb") &&& (1 : Expr))) -
        ((DSL.v "mh" >>> DSL.v "sb") &&& (1 : Expr))) = some (.u64 (BitVec.ofNat 64 (W (bB a L)).toNat)) := by
      simp only [DSL.sub_def, DSL.add_def, DSL.ld_def, DSL.v_def] at hb1 hb2 ⊢
      simp only [eval_bin, hld, hb1, hb2, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
        Bool.false_eq_true, ite_false, Option.map_some, hphl, hmhl]
      rw [score_upd _ _ hVn hdq (by omega) (by omega)]
      congr 4; simp only [W]; omega
    have := exec_store_of (iv := BitVec.ofNat 64 L) (i := .var "lb") hsc2 (ev_var hlb2) he
      (by rw [toNat_ofNat64 (by omega)]; omega) (by simp [Val.ty, hSCe])
    rw [toNat_ofNat64 (by omega)] at this; exact this
  let S3 := S2.setArr "sc" (SC.write L (.u64 (BitVec.ofNat 64 (W (bB a L)).toNat)))
  -- `hp`, `hn`
  have e63 : (BitVec.ofNat 64 63).toNat = 63 := rfl
  have E3 : exec ("hp" ::= DSL.v "ph" >>> (63 : Expr)) S3 = some (S3.setLocal "hp" (.u64 (bit0 64 (o.ph.getLsbD 63)))) := by
    apply exec_assign_of
    simp only [S3, S2, DSL.shr_def, DSL.v_def, DSL.ofNat_def, eval_bin, eval_var, eval_lit, State.setArr_locals,
      State.setLocal_locals, String.reduceEq, ite_false, hph1, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, e63, Nat.reduceLT, ite_true, Option.map_some]
    rw [shr63_eq]
  let S4 := S3.setLocal "hp" (.u64 (bit0 64 (o.ph.getLsbD 63)))
  have E4 : exec ("hn" ::= DSL.v "mh" >>> (63 : Expr)) S4 = some (S4.setLocal "hn" (.u64 (bit0 64 (o.mh.getLsbD 63)))) := by
    apply exec_assign_of
    simp only [S4, S3, S2, DSL.shr_def, DSL.v_def, DSL.ofNat_def, eval_bin, eval_var, eval_lit, State.setArr_locals,
      State.setLocal_locals, String.reduceEq, ite_false, hmh1, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, e63, Nat.reduceLT, ite_true, Option.map_some]
    rw [shr63_eq]
  refine ⟨S4.setLocal "hn" (.u64 (bit0 64 (o.mh.getLsbD 63))), ?_, fun z hz hz' => ?_, fun z h1 h2 h3 => ?_, ?_,
    PV.write L (.u64 o.pv), MV.write L (.u64 o.mv), SC.write L (.u64 (BitVec.ofNat 64 (W (bB a L)).toNat)),
    by simp [S4, S3, S2, hpv1], by simp [S4, S3, S2, hmv1], by simp [S4, S3],
    ⟨by simpa using hPVe, by simpa using hMVe, by simpa using hSCe, by simpa using hPVs, by simpa using hMVs,
      by simpa using hSCs⟩, fun q hq1 hq2 => ?_⟩
  · simp only [lastL, Stmt.block_cons₂, Stmt.block_one]
    have hx1' : exec (blockStmt (DSL.v "lb")) S = some S1 := hx1
    rw [exec_seq_of hx1', exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, E4]
  · obtain ⟨n1, n2, n3, n4⟩ := blkL_not hz
    simp only [S4, S3, S2, State.setLocal_locals, State.setArr_locals, n2, n3, hz', ite_false]
    exact hL1 z hz
  · simp only [S4, S3, S2, State.setLocal_arrs, State.setArr_arrs, h3, ite_false]
    rw [harr1 z h1 h2]; exact hA z h1 h2 h3
  · intro hm
    have h1 := (hho 63 (by omega) (by omega)).1
    have h2 := (hho 63 (by omega) (by omega)).2
    rw [show 64 * L + 63 + 1 = 64 * (L + 1) by omega] at h1 h2
    exact ⟨by rw [← h1]; simp [S4], by rw [← h2]; simp⟩
  · by_cases hqL : q = L
    · subst hqL
      exact ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo, by simp [W]⟩
    · obtain ⟨x', y', hx', hy', he', hs'⟩ := hblk q hq1 (by omega)
      have hlt : q < L := by omega
      simp only [hlt, ite_true] at he' hs'
      exact ⟨x', y', by simp [hqL, hx'], by simp [hqL, hy'], he', by simp [hqL, hs']⟩

/-! ## Extending the block range by one block -/

section
open DSL

/-- The extension statement of a column. -/
def extS : Stmt := when (v "ext" =ᵤ 1) (block [
  "lb" ::= v "lb" + 1,
  "bn" ::= blkB (v "lb"),
  st "pv" (v "lb") (~~~0),
  st "mv" (v "lb") 0,
  blockStmt (v "lb"),
  "sb" ::= (v "bn" - 1) - (v "lb" <<< (6 : Expr)),
  st "sc" (v "lb") (((v "s0" + (v "bn" - v "bl")) + ((v "ph" >>> v "sb") &&& 1)) - ((v "mh" >>> v "sb") &&& 1))
])

end

theorem prune_ext {a b : List (BitVec 8)} {K j : Nat} {V : Nat → Int} {T B Bx : Nat}
    (P : PCtx a b K j V T B Bx) (nb : Nat) (PEQ : Buf) (Sc : State) (hSc : PScOK a b nb PEQ j Sc)
    (fb L : Nat) (e : Bool) (hT : T ≤ 64 * fb) (hfl : fb ≤ L) (_hL : L < nb) (hBL : B = bB a L)
    (he : e = true → L + 1 < nb) (hBxe : Bx = bB a (if e then L + 1 else L)) (S : State)
    (hext : S.locals "ext" = some (.u64 (BitVec.ofNat 64 (if e then 1 else 0))))
    (hlb : S.locals "lb" = some (.u64 (BitVec.ofNat 64 L)))
    (hbl : S.locals "bl" = some (.u64 (BitVec.ofNat 64 (bB a L))))
    (hs0 : S.locals "s0" = some (.u64 (BitVec.ofNat 64 (V (bB a L)).toNat)))
    (hm : S.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)))
    (hLoc : ∀ y, y ∉ blkL → y ≠ "sb" → S.locals y = Sc.locals y)
    (hAr : ∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → S.arrs y = Sc.arrs y)
    (hhp : 64 * (L + 1) < a.length →
        S.locals "hp" = some (.u64 (bit0 64 (decide (colP a b V j T Bx (64 * (L + 1)) - V (64 * (L + 1)) = 1)))) ∧
        S.locals "hn" = some (.u64 (bit0 64 (decide (colP a b V j T Bx (64 * (L + 1)) - V (64 * (L + 1)) = -1)))))
    (PV MV SC : Buf) (hpv : S.arrs "pv" = some PV) (hmv : S.arrs "mv" = some MV) (hsc : S.arrs "sc" = some SC)
    (hbufs : BufsOK nb PV MV SC) (hblk : ∀ q, fb ≤ q → q ≤ L → BlkData a (colP a b V j T Bx) PV MV SC q) :
    ∃ S', exec extS S = some S' ∧
      (∀ y, y ∉ blkL → y ∉ ["lb", "bn", "sb"] → S'.locals y = S.locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → S'.arrs y = S.arrs y) ∧
      S'.locals "lb" = some (.u64 (BitVec.ofNat 64 (if e then L + 1 else L))) ∧
      ∃ PV MV SC, S'.arrs "pv" = some PV ∧ S'.arrs "mv" = some MV ∧ S'.arrs "sc" = some SC ∧ BufsOK nb PV MV SC ∧
        ∀ q, fb ≤ q → q ≤ (if e then L + 1 else L) → BlkData a (colP a b V j T Bx) PV MV SC q := by
  cases e with
  | false =>
    refine ⟨S, ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl, by simpa using hlb, PV, MV, SC, hpv, hmv, hsc, hbufs,
      fun q h1 h2 => hblk q h1 (by simpa using h2)⟩
    simp only [extS, DSL.when_def, DSL.eq_def', DSL.v_def, DSL.ofNat_def]
    rw [exec_ite_false (ev_eq (ev_var hext) (ev_lit S 1) (by simp) (by omega) |>.trans (by simp))]
    rfl
  | true =>
  simp only [ite_true] at hext hBxe ⊢
  have he' := he rfl
  obtain ⟨L', hL'⟩ : ∃ L', L' = L + 1 := ⟨_, rfl⟩
  rw [← hL'] at hBxe he' hhp ⊢
  obtain ⟨hPVe, hMVe, hSCe, hPVs, hMVs, hSCs⟩ := hbufs
  have hj := P.hj
  have hbd := P.hbd
  have hpos := P.hpos
  have hnbv := hSc.nb_eq
  have hnb : 256 * nb < 2 ^ 63 := by omega
  have h64 : 64 * L' < a.length := by omega
  have hBfull : bB a L = 64 * L' := by unfold bB; omega
  have hbB' : 64 * L' < bB a L' ∧ bB a L' ≤ 64 * L' + 64 ∧ bB a L' ≤ a.length := by unfold bB; omega
  have C := P.C
  let W := colP a b V j T Bx
  -- `lb`, `bn`
  let S1 := S.setLocal "lb" (.u64 (BitVec.ofNat 64 L'))
  have E1 : exec ("lb" ::= DSL.v "lb" + 1) S = some S1 := by
    apply exec_assign_of; rw [hL']; exact ev_add (ev_var hlb) (ev_lit S 1)
  have hm1 : S1.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by simp [S1, hm]
  let S2 := S1.setLocal "bn" (.u64 (BitVec.ofNat 64 (bB a L')))
  have E2 : exec ("bn" ::= blkB (DSL.v "lb")) S1 = some S2 :=
    exec_assign_of (ev_blkB (ev_var (by simp [S1])) hm1 (by omega) (by omega))
  have hlb2 : S2.locals "lb" = some (.u64 (BitVec.ofNat 64 L')) := by simp [S2, S1]
  have eL : (BitVec.ofNat 64 L').toNat = L' := toNat_ofNat64 (by omega)
  -- clearing block L'
  let S3 := S2.setArr "pv" (PV.write L' (.u64 (~~~0#64)))
  have E3 : exec (DSL.st "pv" (DSL.v "lb") (~~~(0 : Expr))) S2 = some S3 := by
    have := exec_store_of (iv := BitVec.ofNat 64 L') (i := .var "lb") (e := ~~~(0 : Expr)) (v := .u64 (~~~0#64)) (buf := PV) (a := "pv") (st := S2)
      (by simp [S2, S1, hpv]) (ev_var hlb2) rfl (by rw [eL]; omega) (by simp [Val.ty, hPVe])
    rw [eL] at this; exact this
  let S4 := S3.setArr "mv" (MV.write L' (.u64 0#64))
  have E4 : exec (DSL.st "mv" (DSL.v "lb") (0 : Expr)) S3 = some S4 := by
    have := exec_store_of (iv := BitVec.ofNat 64 L') (i := .var "lb") (e := (0 : Expr)) (v := .u64 0#64) (buf := MV) (a := "mv") (st := S3)
      (by simp [S3, S2, S1, hmv]) (ev_var (by simp [S3, hlb2])) rfl (by rw [eL]; omega) (by simp [Val.ty, hMVe])
    rw [eL] at this; exact this
  -- the block step on block L'
  have hbelow : Enc a V L' (~~~0#64) 0#64 := Enc.below (B := B) (by omega) C.below
  obtain ⟨hPe, hPs, hPd⟩ := hSc.peqOK
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc L' he'
  have hidx := idx_lt hc he'
  have eidx : (BitVec.ofNat 64 (b[j].toNat * nb) + BitVec.ofNat 64 L').toNat = b[j].toNat * nb + L' :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := enc_colP (K : Int) j hj V T B Bx C P.hBx P.hBxm P.hext L' (by omega) (by omega)
    (~~~0#64) 0#64 eqv hbelow heqb
  obtain ⟨hhp0, hhn0⟩ := hhp h64
  have hbase : S4.locals "base" = some (.u64 (BitVec.ofNat 64 (b[j].toNat * nb))) := by
    simp only [S4, S3, S2, S1, State.setArr_locals, State.setLocal_locals, String.reduceEq, ite_false]
    rw [hLoc "base" (by simp [blkL]) (by simp), hSc.base, base_val b j hj]
  obtain ⟨S5, hx5, hpv5, hmv5, hph5, hmh5, hloc5, harr5⟩ :=
    blockStmt_exec S4 "lb" L' (by omega) (by simp) (PV.write L' (.u64 (~~~0#64))) (MV.write L' (.u64 0#64)) PEQ
      (~~~0#64) 0#64 eqv (BitVec.ofNat 64 (b[j].toNat * nb))
      (decide (W (64 * L') - V (64 * L') = 1)) (decide (W (64 * L') - V (64 * L') = -1))
      (by simp [S4, S3, hlb2]) (by simp [S4, S3, S2, S1]) (by simp [S4])
      (by simp only [S4, S3, S2, S1, State.setArr_arrs, State.setLocal_arrs, String.reduceEq, ite_false]
          rw [hAr "peq" (by simp) (by simp) (by simp)]; exact hSc.peq)
      hbase (by simp [S4, S3, S2, S1, hhp0, W]) (by simp [S4, S3, S2, S1, hhn0, W])
      (by simp; omega) (by simp; omega) (by simpa using hPVe) (by simpa using hMVe) (by simp) (by simp)
      (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  generalize blockStep (~~~0#64) 0#64 eqv _ _ = o at hbo hho hpv5 hmv5 hph5 hmh5
  have hl5 : ∀ z, z ∉ ["pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"] → z ≠ "lb" → z ≠ "bn" →
      S5.locals z = S.locals z := by
    intro z h1 h2 h3
    rw [hloc5 z h1]; simp [S4, S3, S2, S1, h2, h3]
  -- `sb`
  let sb := bB a L' - 1 - 64 * L'
  have hsb : 64 * L' + sb + 1 = bB a L' := by omega
  have hsb64 : sb < 64 := by omega
  have hlb5 : S5.locals "lb" = some (.u64 (BitVec.ofNat 64 L')) := by
    rw [hloc5 "lb" (by simp)]; simp [S4, S3, hlb2]
  have hbn5 : S5.locals "bn" = some (.u64 (BitVec.ofNat 64 (bB a L'))) := by
    rw [hloc5 "bn" (by simp)]; simp [S4, S3, S2]
  have E6 : exec ("sb" ::= (DSL.v "bn" - 1) - (DSL.v "lb" <<< (6 : Expr))) S5 =
      some (S5.setLocal "sb" (.u64 (BitVec.ofNat 64 sb))) := by
    apply exec_assign_of
    have h1 := ev_sub (ev_var hbn5) (ev_lit S5 1) (by omega) (by omega)
    have h2 := ev_shl (s := 6) (ev_var hlb5) (by omega)
    rw [show L' * 2 ^ 6 = 64 * L' by omega] at h2
    simp only [DSL.sub_def, DSL.shl_def, DSL.v_def, DSL.ofNat_def]
    exact Eq.trans (ev_sub h1 h2 (by omega) (by omega)) rfl
  let S6 := S5.setLocal "sb" (.u64 (BitVec.ofNat 64 sb))
  -- the score of block L'
  have hphl := (hho sb hsb64 (by omega)).1
  have hmhl := (hho sb hsb64 (by omega)).2
  rw [hsb] at hphl hmhl
  have hsc6 : S6.arrs "sc" = some SC := by
    simp only [S6, State.setLocal_arrs]; rw [harr5 "sc" (by simp) (by simp)]; simp [S4, S3, S2, S1, hsc]
  have hVB : V (bB a L') = V (bB a L) + ((bB a L' - bB a L : Nat) : Int) := by
    have := below_add (m := a.length) (B := B) C.below (bB a L' - bB a L) (by omega)
    rw [hBL, show bB a L + (bB a L' - bB a L) = bB a L' by omega] at this; exact this
  have hVn := P.V_nonneg (bB a L) (by omega)
  have hVn' := P.V_nonneg (bB a L') hbB'.2.2
  have hWb := P.W_bounds (bB a L') hbB'.2.2
  have hdq := P.dh (bB a L') (by omega)
  have hVle := P.hle (bB a L')
  have hs06 : S6.locals "s0" = some (.u64 (BitVec.ofNat 64 (V (bB a L)).toNat)) := by
    simp only [S6, State.setLocal_locals, String.reduceEq, ite_false]; rw [hl5 "s0" (by simp) (by simp) (by simp)]
    exact hs0
  have hbl6 : S6.locals "bl" = some (.u64 (BitVec.ofNat 64 (bB a L))) := by
    simp only [S6, State.setLocal_locals, String.reduceEq, ite_false]; rw [hl5 "bl" (by simp) (by simp) (by simp)]
    exact hbl
  have hsum := ev_add (ev_var hs06) (ev_sub (ev_var (by simp [S6, hbn5] : S6.locals "bn" = _)) (ev_var hbl6)
    (show bB a L ≤ bB a L' by omega) (by omega))
  have esum : (V (bB a L)).toNat + (bB a L' - bB a L) = (V (bB a L')).toNat := by omega
  rw [esum] at hsum
  have hb1 := ev_bit (st := S6) (x := "ph") (w := o.ph) (s := sb) (by simp [S6, hph5]) (by simp [S6]) hsb64
  have hb2 := ev_bit (st := S6) (x := "mh") (w := o.mh) (s := sb) (by simp [S6, hmh5]) (by simp [S6]) hsb64
  have hlb6 : S6.locals "lb" = some (.u64 (BitVec.ofNat 64 L')) := by simp [S6, hlb5]
  have E7 : exec (DSL.st "sc" (DSL.v "lb") (((DSL.v "s0" + (DSL.v "bn" - DSL.v "bl")) +
      ((DSL.v "ph" >>> DSL.v "sb") &&& (1 : Expr))) - ((DSL.v "mh" >>> DSL.v "sb") &&& (1 : Expr)))) S6 =
      some (S6.setArr "sc" (SC.write L' (.u64 (BitVec.ofNat 64 (W (bB a L')).toNat)))) := by
    have he : eval S6 (((DSL.v "s0" + (DSL.v "bn" - DSL.v "bl")) + ((DSL.v "ph" >>> DSL.v "sb") &&& (1 : Expr))) -
        ((DSL.v "mh" >>> DSL.v "sb") &&& (1 : Expr))) = some (.u64 (BitVec.ofNat 64 (W (bB a L')).toNat)) := by
      simp only [DSL.sub_def, DSL.add_def, DSL.v_def] at hb1 hb2 hsum ⊢
      simp only [eval_bin, hsum, hb1, hb2, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
        Bool.false_eq_true, ite_false, Option.map_some, hphl, hmhl]
      rw [score_upd _ _ hVn' hdq (by omega) (by omega)]
      congr 4; simp only [W]; omega
    have := exec_store_of (iv := BitVec.ofNat 64 L') (i := .var "lb") hsc6 (ev_var hlb6) he
      (by rw [eL]; omega) (by simp [Val.ty, hSCe])
    rw [eL] at this; exact this
  refine ⟨S6.setArr "sc" (SC.write L' (.u64 (BitVec.ofNat 64 (W (bB a L')).toNat))), ?_, fun z hz hz' => ?_,
    fun z h1 h2 h3 => ?_, by simp [hlb6],
    (PV.write L' (.u64 (~~~0#64))).write L' (.u64 o.pv), (MV.write L' (.u64 0#64)).write L' (.u64 o.mv),
    SC.write L' (.u64 (BitVec.ofNat 64 (W (bB a L')).toNat)),
    by simp [S6, hpv5], by simp [S6, hmv5], by simp,
    ⟨by simpa using hPVe, by simpa using hMVe, by simpa using hSCe, by simpa using hPVs, by simpa using hMVs,
      by simpa using hSCs⟩, fun q hq1 hq2 => ?_⟩
  · have hcond : eval S (DSL.v "ext" =ᵤ (1 : Expr)) = some (.bool true) := by
      simp only [DSL.eq_def', DSL.v_def, DSL.ofNat_def]
      exact (ev_eq (ev_var hext) (ev_lit S 1) (by simp) (by omega)).trans (by simp)
    simp only [extS, DSL.when_def, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_ite_true hcond]
    have hx5' : exec (blockStmt (DSL.v "lb")) S4 = some S5 := hx5
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of E4, exec_seq_of hx5', exec_seq_of E6, E7]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz'
    obtain ⟨n1, n2, n3, n4⟩ := blkL_not hz
    simp only [S6, State.setArr_locals, State.setLocal_locals, hz'.2.2, ite_false]
    exact hl5 z n4 hz'.1 hz'.2.1
  · simp only [S6, State.setArr_arrs, State.setLocal_arrs, h3, ite_false]
    rw [harr5 z h1 h2]; simp [S4, S3, S2, S1, h1, h2]
  · by_cases hqL : q = L'
    · subst hqL
      exact ⟨o.pv, o.mv, by simp, by simp, hbo, by simp [W]⟩
    · obtain ⟨x', y', hx', hy', he', hs'⟩ := hblk q hq1 (by omega)
      exact ⟨x', y', by simp [hqL, hx'], by simp [hqL, hy'], he', by simp [hqL, hs']⟩

/-! ## One column -/

section
open DSL

/-- The statements of a column before the block loop. -/
def headL : List Stmt := [
  "jj" ::= v "j" + 1,
  "bl" ::= blkB (v "lb"),
  "s0" ::= ld "sc" (v "lb"),
  "o1" ::= (v "m" - v "bl") + v "j",
  "ext" ::= sel ((v "lb" + 1 <ᵤ v "nb") &&& (v "s0" + absd (v "o1") (v "n") ≤ᵤ v "kt")) 1 0,
  "base" ::= cast .u64 (ld "b" (v "j")) * v "nb",
  "hp" ::= 1,
  "hn" ::= 0
]

theorem pruneColumnStmt_eq : pruneColumnStmt =
    Stmt.block (headL ++ ([for_ "k" (v "fb") (v "lb") pFullBlockStmt] ++ (lastL ++ ([extS] ++ tailL)))) := rfl

end

/-- Locals written by a pruned column. -/
def pcolL : List String := ["j", "jj", "bl", "s0", "o1", "ext", "base", "hp", "hn", "k", "pvk", "mvk", "eq", "xv",
  "xh", "ph", "mh", "php", "mhp", "sb", "bn", "lb", "fb", "ok"]

/-- What a pruned round provides to its columns (`S0`: the state before the column loop). -/
structure PRoundOK (a b : List (BitVec 8)) (K nb : Nat) (PEQ : Buf) (S0 : State) : Prop where
  m : S0.locals "m" = some (.u64 (BitVec.ofNat 64 a.length))
  n : S0.locals "n" = some (.u64 (BitVec.ofNat 64 b.length))
  lnb : S0.locals "nb" = some (.u64 (BitVec.ofNat 64 nb))
  kt : S0.locals "kt" = some (.u64 (BitVec.ofNat 64 K))
  arrB : S0.arrs "b" = some (DP.bytes b)
  peq : S0.arrs "peq" = some PEQ
  peqOK : PeqOK a nb PEQ
  nb_eq : nb = (a.length - 1) / 64 + 1
  hK : K < 2 ^ 61
  hbd : a.length + b.length < 2 ^ 60
  hpos : 0 < a.length

/-- Invariant of the column loop of a pruned round. -/
def PColB (a b : List (BitVec 8)) (K nb : Nat) (S0 : State) (j : Nat) (st : State) : Prop :=
  (∀ y, y ∉ pcolL → st.locals y = S0.locals y) ∧
  (∀ y, y ≠ "pv" → y ≠ "mv" → y ≠ "sc" → st.arrs y = S0.arrs y) ∧
  ∃ PV MV SC, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ st.arrs "sc" = some SC ∧ BufsOK nb PV MV SC ∧
    ((st.locals "ok" = some (.u64 (BitVec.ofNat 64 1)) ∧
      ∃ V fb lb, st.locals "fb" = some (.u64 (BitVec.ofNat 64 fb)) ∧
        st.locals "lb" = some (.u64 (BitVec.ofNat 64 lb)) ∧ fb ≤ lb ∧ lb < nb ∧
        ColP (a := a) (b := b) (K : Int) j V (64 * fb) (bB a lb) ∧ (∀ i, V i ≤ i + j) ∧
        ∀ q, fb ≤ q → q ≤ lb → BlkData a V PV MV SC q) ∨
     (st.locals "ok" = some (.u64 (BitVec.ofNat 64 0)) ∧ K < editDist a b))

theorem absd_nat (x y : Nat) : (if y ≤ x then x - y else y - x) = (x - y) + (y - x) := by
  split <;> omega

theorem PBlk.setK {a : List (BitVec 8)} {nb : Nat} {V W : Nat → Int} {fb lb : Nat} {Sc : State} {q : Nat}
    {st : State} (h : PBlk a nb V W fb lb Sc q st) (v : Val) : PBlk a nb V W fb lb Sc q (st.setLocal "k" v) := by
  obtain ⟨hL, hA, hhp, hhn, rest⟩ := h
  refine ⟨fun y hy => ?_, fun y h1 h2 h3 => by simpa using hA y h1 h2 h3, by simpa using hhp, by simpa using hhn,
    by simpa using rest⟩
  have : y ≠ "k" := fun h => hy (by simp [h, blkL])
  simp [this, hL y hy]

theorem not_pcolL {y : String} (hy : y ∉ pcolL) :
    y ∉ blkL ∧ y ∉ ["lb", "bn", "sb"] ∧ y ≠ "sb" ∧ y ∉ ["bl", "lb", "fb", "ok"] ∧
    y ∉ ["j", "jj", "bl", "s0", "o1", "ext", "base", "hp", "hn"] := by
  simp only [pcolL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23,
    n24⟩ := hy
  simp [blkL, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22,
    n23, n24]

set_option maxHeartbeats 1000000 in
-- The linter misreports arguments of a `simp only` whose removal breaks the proof.
set_option linter.unusedSimpArgs false in
theorem prune_column_step {a b : List (BitVec 8)} {K nb : Nat} {PEQ : Buf} {S0 : State}
    (hR : PRoundOK a b K nb PEQ S0) (j : Nat) (hj : j < b.length) (st : State) (hI : PColB a b K nb S0 j st) :
    ∃ st', exec (DSL.when (DSL.v "ok" =ᵤ (1 : Expr)) pruneColumnStmt) (st.setLocal "j" (.u64 (BitVec.ofNat 64 j))) =
      some st' ∧ PColB a b K nb S0 (j + 1) st' := by
  obtain ⟨hL, hA, PV, MV, SC, hpv, hmv, hsc, hbufs, hok | ⟨hok, hfail⟩⟩ := hI
  rotate_left
  · -- a failed round: nothing happens
    refine ⟨st.setLocal "j" (.u64 (BitVec.ofNat 64 j)), ?_, ?_⟩
    · simp only [DSL.when_def, DSL.eq_def', DSL.v_def, DSL.ofNat_def]
      rw [exec_ite_false ((ev_eq (st := st.setLocal "j" (.u64 (BitVec.ofNat 64 j))) (ev_var (by simpa using hok))
        (ev_lit _ 1) (by omega) (by omega)).trans (by simp))]
      rfl
    · refine ⟨fun y hy => ?_, fun y h1 h2 h3 => by simpa using hA y h1 h2 h3, PV, MV, SC, by simpa using hpv,
        by simpa using hmv, by simpa using hsc, hbufs, Or.inr ⟨by simpa using hok, hfail⟩⟩
      have : y ≠ "j" := fun h => hy (by simp [h, pcolL])
      simp [this, hL y hy]
  obtain ⟨hok, V, fb, L, hfbv, hlbv, hfl, hLn, C, hle, hblk⟩ := hok
  obtain ⟨hPVe, hMVe, hSCe, hPVs, hMVs, hSCs⟩ := hbufs
  have hbd := hR.hbd
  have hpos := hR.hpos
  have hK := hR.hK
  have hnbv := hR.nb_eq
  have hnb : 256 * nb < 2 ^ 63 := by omega
  have lm : st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by rw [hL "m" (by simp [pcolL])]; exact hR.m
  have ln : st.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) := by rw [hL "n" (by simp [pcolL])]; exact hR.n
  have lnb : st.locals "nb" = some (.u64 (BitVec.ofNat 64 nb)) := by rw [hL "nb" (by simp [pcolL])]; exact hR.lnb
  have lkt : st.locals "kt" = some (.u64 (BitVec.ofNat 64 K)) := by rw [hL "kt" (by simp [pcolL])]; exact hR.kt
  have ab : st.arrs "b" = some (DP.bytes b) := by rw [hA "b" (by simp) (by simp) (by simp)]; exact hR.arrB
  have apeq : st.arrs "peq" = some PEQ := by rw [hA "peq" (by simp) (by simp) (by simp)]; exact hR.peq
  -- the geometry of the column
  let B := bB a L
  have hBdef : B = min (64 * (L + 1)) a.length := rfl
  have hBv : 64 * L < B ∧ B ≤ 64 * L + 64 ∧ B ≤ a.length := by omega
  have hVBn : 0 ≤ V B := by have := C.up B hBv.2.2; simp only [D] at this; omega
  have hVBle := hle B
  let o1 := a.length - B + j
  let E : Prop := L + 1 < nb ∧ (V B).toNat + ((o1 - b.length) + (b.length - o1)) ≤ K
  obtain ⟨e, he_def⟩ : ∃ e : Bool, e = decide E := ⟨_, rfl⟩
  have he : e = true → L + 1 < nb := fun h => by rw [he_def] at h; exact (of_decide_eq_true h).1
  let Lx := if e then L + 1 else L
  have hLx : L ≤ Lx ∧ Lx < nb ∧ Lx ≤ L + 1 := by
    simp only [Lx]; split
    · have := he ‹_›; omega
    · omega
  let Bx := bB a Lx
  have hBxv : B ≤ Bx ∧ Bx ≤ a.length := by simp only [Bx, bB] at hBdef ⊢; omega
  have hext : B < a.length → Rel a b K B j → B < Bx := by
    intro hBm hrel
    have hVD := C.ex B hBv.2.2 hrel
    unfold Rel off at hrel
    have hE : E := by
      refine ⟨by omega, ?_⟩
      have : ((V B).toNat : Int) = V B := Int.toNat_of_nonneg hVBn
      simp only [o1]; omega
    have : e = true := by rw [he_def]; exact decide_eq_true hE
    simp only [Bx, Lx, this, ite_true, bB] at hBdef ⊢; omega
  let T := 64 * fb
  let W := colP a b V j T Bx
  have P : PCtx a b K j V T B Bx := ⟨C, hj, hBxv.1, hBxv.2, hext, hle, hbd, hpos⟩
  have htopd : W T - V T = 1 := by
    by_cases h0 : fb = 0
    · have e0 : T = 0 := by simp only [T]; omega
      rw [e0]; simp only [W, colP_zero, C.row0]; push_cast; omega
    · have e1 : T = (T - 1) + 1 := by simp only [T]; omega
      rw [e1]; simp only [W]; rw [colP_above (a := a) (b := b) V j T Bx (T - 1) (by omega)]; omega
  -- the straight-line head
  obtain ⟨x0, y0, hx0, hy0, he0, hs0⟩ := hblk L hfl (Nat.le_refl _)
  let st0 := st.setLocal "j" (.u64 (BitVec.ofNat 64 j))
  let st1 := st0.setLocal "jj" (.u64 (BitVec.ofNat 64 (j + 1)))
  let st2 := st1.setLocal "bl" (.u64 (BitVec.ofNat 64 B))
  let st3 := st2.setLocal "s0" (.u64 (BitVec.ofNat 64 (V B).toNat))
  let st4 := st3.setLocal "o1" (.u64 (BitVec.ofNat 64 o1))
  let st5 := st4.setLocal "ext" (.u64 (BitVec.ofNat 64 (if e then 1 else 0)))
  let st6 := st5.setLocal "base" (.u64 (BitVec.ofNat 64 (b[j].toNat * nb)))
  let st7 := st6.setLocal "hp" (.u64 (bit0 64 (decide (W T - V T = 1))))
  let st8 := st7.setLocal "hn" (.u64 (bit0 64 (decide (W T - V T = -1))))
  have hst8 : ∀ y, y ∉ ["j", "jj", "bl", "s0", "o1", "ext", "base", "hp", "hn"] → st8.locals y = st.locals y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hy
    simp [st8, st7, st6, st5, st4, st3, st2, st1, st0, n1, n2, n3, n4, n5, n6, n7, n8, n9]
  have harr8 : st8.arrs = st.arrs := rfl
  have E1 : exec ("jj" ::= DSL.v "j" + 1) st0 = some st1 :=
    exec_assign_of (ev_add (ev_var (show st0.locals "j" = some (.u64 (BitVec.ofNat 64 j)) by simp [st0]))
      (ev_lit _ 1))
  have E2 : exec ("bl" ::= blkB (DSL.v "lb")) st1 = some st2 :=
    exec_assign_of (ev_blkB (ev_var (by simp [st1, st0, hlbv])) (by simp [st1, st0, lm]) (by omega) (by omega))
  have E3 : exec ("s0" ::= DSL.ld "sc" (DSL.v "lb")) st2 = some st3 :=
    exec_assign_of (ev_ld_sc (e := .var "lb") (by simp [st2, st1, st0, hsc])
      (ev_var (by simp [st2, st1, st0, hlbv])) (by omega) (by omega) hs0)
  have E4 : exec ("o1" ::= (DSL.v "m" - DSL.v "bl") + DSL.v "j") st3 = some st4 := by
    apply exec_assign_of
    exact ev_add (ev_sub (ev_var (by simp [st3, st2, st1, st0, lm])) (ev_var (by simp [st3, st2]))
      hBv.2.2 (by omega)) (ev_var (by simp [st3, st2, st1, st0]))
  have E5 : exec ("ext" ::= DSL.sel ((DSL.v "lb" + 1 <ᵤ DSL.v "nb") &&&
      (DSL.v "s0" + absd (DSL.v "o1") (DSL.v "n") ≤ᵤ DSL.v "kt")) 1 0) st4 = some st5 := by
    apply exec_assign_of
    have h1 := ev_lt (ev_add (st := st4)
      (ev_var (show st4.locals "lb" = some (.u64 (BitVec.ofNat 64 L)) by simp [st4, st3, st2, st1, st0, hlbv]))
      (ev_lit _ 1))
      (ev_var (show st4.locals "nb" = some (.u64 (BitVec.ofNat 64 nb)) by simp [st4, st3, st2, st1, st0, lnb]))
      (by omega) (by omega)
    have hab := ev_absd (st := st4) (x := o1) (y := b.length)
      (ev_var (show st4.locals "o1" = some (.u64 (BitVec.ofNat 64 o1)) by simp [st4]))
      (ev_var (show st4.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) by simp [st4, st3, st2, st1, st0, ln]))
      (by omega) (by omega)
    rw [absd_nat] at hab
    have h2 := ev_le (ev_add (ev_var (show st4.locals "s0" = some (.u64 (BitVec.ofNat 64 (V B).toNat)) by
      simp [st4, st3])) hab)
      (ev_var (show st4.locals "kt" = some (.u64 (BitVec.ofNat 64 K)) by simp [st4, st3, st2, st1, st0, lkt]))
      (by omega) (by omega)
    simp only [DSL.sel_def, DSL.and_def, DSL.lt_def', DSL.le_def', DSL.add_def, DSL.v_def, DSL.ofNat_def] at h1 h2 ⊢
    rw [ev_sel (ev_band h1 h2) (ev_lit _ 1) (ev_lit _ 0)]
    congr 4
    rw [he_def]
    by_cases h1' : L + 1 < nb <;> by_cases h2' : (V B).toNat + ((o1 - b.length) + (b.length - o1)) ≤ K <;>
      simp [E, h1', h2']
  have ej : j % 18446744073709551616 = j := Nat.mod_eq_of_lt (by omega)
  have E6 : exec ("base" ::= DSL.cast .u64 (DSL.ld "b" (DSL.v "j")) * DSL.v "nb") st5 = some st6 := by
    apply exec_assign_of
    simp [st5, st4, st3, st2, st1, st0, eval_load_eq, ab, lnb, DP.bytes, Buf.ofList, ej, hj, evalCast,
      Val.ofNat, Val.toNat, evalBin, binBV, BinOp.isCmp, arithBV]
    rw [← ofNat_mul64]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have E7 : exec ("hp" ::= 1) st6 = some st7 := by
    apply exec_assign_of; simp [htopd]; rfl
  have E8 : exec ("hn" ::= 0) st7 = some st8 := by
    apply exec_assign_of; simp [htopd]; rfl
  have Ehead : exec (Stmt.block headL) st0 = some st8 := by
    simp only [headL, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of E4, exec_seq_of E5, exec_seq_of E6,
      exec_seq_of E7, E8]
  -- the block loop over `fb ≤ k < lb`
  have hSc : PScOK a b nb PEQ j st8 :=
    ⟨by simp [st8, st7, st6, base_val b j hj], by rw [harr8]; exact apeq, hR.peqOK, hnbv⟩
  have hB0 : PBlk a nb V W fb L st8 (fb + 0) st8 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, by simp [st8, st7, T], by simp [st8, T], PV, MV, SC,
      by rw [harr8]; exact hpv, by rw [harr8]; exact hmv, by rw [harr8]; exact hsc,
      ⟨hPVe, hMVe, hSCe, hPVs, hMVs, hSCs⟩, fun q hq1 hq2 => ?_⟩
    have : ¬ q < fb + 0 := by omega
    simp only [this, ite_false]
    exact hblk q hq1 hq2
  have hlb8 : st8.locals "lb" = some (.u64 (BitVec.ofNat 64 L)) := by
    rw [hst8 "lb" (by simp)]; simpa using hlbv
  have hfb8 : st8.locals "fb" = some (.u64 (BitVec.ofNat 64 fb)) := by
    rw [hst8 "fb" (by simp)]; simpa using hfbv
  have hcnt : (BitVec.ofNat 64 L).toNat - (BitVec.ofNat 64 fb).toNat = L - fb := by
    rw [toNat_ofNat64 (by omega), toNat_ofNat64 (by omega)]
  have hLB : bB a L ≤ Bx := hBxv.1
  obtain ⟨S, hBS, hxS⟩ := exec_loop_inv (st := st8) (i := "k") (lo := .var "fb") (hi := .var "lb")
    (body := pFullBlockStmt) (Inv := fun t s => PBlk a nb V W fb L st8 (fb + t) s)
    (l := BitVec.ofNat 64 fb) (h := BitVec.ofNat 64 L) hfb8 hlb8
    (fun t s ht hI => by
      rw [hcnt] at ht
      rw [ofNat64_add]
      obtain ⟨s', hx, hI'⟩ := prune_fullBlock_step P nb PEQ st8 hSc fb L (Nat.le_refl _) hLn hLB (fb + t)
        (by omega) (by omega) s hI
      exact ⟨s', hx, by rw [show fb + (t + 1) = fb + t + 1 by omega]; exact hI'⟩) hB0
  rw [hcnt, ofNat64_add, show fb + (L - fb) = L by omega] at hxS
  replace hBS : PBlk a nb V W fb L st8 L S := by
    have e : fb + ((BitVec.ofNat 64 L).toNat - (BitVec.ofNat 64 fb).toNat) = L := by rw [hcnt]; omega
    rw [e] at hBS; exact hBS
  have Eloop : exec (Stmt.block [DSL.for_ "k" (DSL.v "fb") (DSL.v "lb") pFullBlockStmt]) st8 =
      some (S.setLocal "k" (.u64 (BitVec.ofNat 64 L))) := hxS
  -- the last block
  obtain ⟨S9, Elast, hL9, hA9, hhp9, PV9, MV9, SC9, hpv9, hmv9, hsc9, hbufs9, hblk9⟩ :=
    prune_last P nb PEQ st8 hSc fb L (Nat.le_refl _) hfl hLn hLB hlb8 (by simp [st8, st7, st6, st5, st4, st3, st2]; rfl)
      _ (hBS.setK _)
  -- the extension
  have l9 : ∀ y, y ∉ blkL → y ≠ "sb" → y ∉ ["j", "jj", "bl", "s0", "o1", "ext", "base", "hp", "hn"] →
      S9.locals y = st.locals y := fun y h1 h2 h3 => by rw [hL9 y h1 h2, hst8 y h3]
  obtain ⟨S10, Eext, hL10, hA10, hlb10, PV10, MV10, SC10, hpv10, hmv10, hsc10, hbufs10, hblk10⟩ :=
    prune_ext P nb PEQ st8 hSc fb L e (Nat.le_refl _) hfl hLn rfl he rfl S9
      (by rw [hL9 "ext" (by simp [blkL]) (by simp)]; simp [st8, st7, st6, st5])
      (by rw [hL9 "lb" (by simp [blkL]) (by simp)]; exact hlb8)
      (by rw [hL9 "bl" (by simp [blkL]) (by simp)]; simp [st8, st7, st6, st5, st4, st3, st2]; rfl)
      (by rw [hL9 "s0" (by simp [blkL]) (by simp)]; simp [st8, st7, st6, st5, st4, st3]; rfl)
      (by rw [l9 "m" (by simp [blkL]) (by simp) (by simp)]; exact lm)
      hL9 hA9 hhp9 PV9 MV9 SC9 hpv9 hmv9 hsc9 hbufs9 hblk9
  -- the tail
  have l10 : ∀ y, y ∉ blkL → y ∉ ["lb", "bn", "sb"] → y ∉ ["j", "jj", "bl", "s0", "o1", "ext", "base", "hp", "hn"] →
      S10.locals y = st.locals y := fun y h1 h2 h3 => by
    rw [hL10 y h1 h2, l9 y h1 (fun h => h2 (by simp [h])) h3]
  have hPL : PLoc S10 a.length b.length ((a.length - 1) / 64 + 1) K (j + 1) :=
    ⟨by rw [l10 "m" (by simp [blkL]) (by simp) (by simp)]; exact lm,
      by rw [l10 "n" (by simp [blkL]) (by simp) (by simp)]; exact ln,
      by rw [l10 "nb" (by simp [blkL]) (by simp) (by simp), ← hnbv]; exact lnb,
      by rw [l10 "kt" (by simp [blkL]) (by simp) (by simp)]; exact lkt,
      by rw [hL10 "jj" (by simp [blkL]) (by simp), hL9 "jj" (by simp [blkL]) (by simp)]; simp [st8, st7, st6, st5,
        st4, st3, st2, st1]⟩
  have hfb10 : S10.locals "fb" = some (.u64 (BitVec.ofNat 64 fb)) := by
    rw [l10 "fb" (by simp [blkL]) (by simp) (by simp)]; exact hfbv
  have hSCs10 := hbufs10.2.2.2.2.2
  obtain ⟨S11, Etail, hL11, hA11, fb', lb', hfb11, hlb11, hf1, hf2, hf3, CP, hok11⟩ :=
    prune_tail P S10 hK hPL fb Lx hfb10 hlb10 rfl rfl (by omega) (by omega) SC10 hsc10 (by omega)
      (fun q h1 h2 => (hblk10 q h1 h2).choose_spec.choose_spec.2.2.2)
  refine ⟨S11, ?_, ?_⟩
  · -- execution
    have hcond : eval st0 (DSL.v "ok" =ᵤ (1 : Expr)) = some (.bool true) := by
      simp only [DSL.eq_def', DSL.v_def, DSL.ofNat_def]
      exact (ev_eq (ev_var (show st0.locals "ok" = some (.u64 (BitVec.ofNat 64 1)) by simpa [st0] using hok))
        (ev_lit _ 1) (by omega) (by omega)).trans (by simp)
    simp only [DSL.when_def]
    rw [exec_ite_true hcond, pruneColumnStmt_eq, exec_block_append, Ehead, Option.bind_some, exec_block_append,
      Eloop, Option.bind_some, exec_block_append, Elast, Option.bind_some, exec_block_append, Stmt.block_one,
      Eext, Option.bind_some]
    exact Etail
  · -- the invariant
    have hok10 : S10.locals "ok" = some (.u64 (BitVec.ofNat 64 1)) := by
      rw [l10 "ok" (by simp [blkL]) (by simp) (by simp)]; exact hok
    refine ⟨fun y hy => ?_, fun y h1 h2 h3 => ?_, PV10, MV10, SC10, by rw [hA11]; exact hpv10,
      by rw [hA11]; exact hmv10, by rw [hA11]; exact hsc10, hbufs10, ?_⟩
    · obtain ⟨n1, n2, n3, n4, n5⟩ := not_pcolL hy
      rw [hL11 y n4, l10 y n1 n2 n5, hL y hy]
    · rw [hA11, hA10 y h1 h2 h3, hA9 y h1 h2 h3, harr8, hA y h1 h2 h3]
    · rcases hok11 with h | ⟨h, hfail⟩
      · refine Or.inl ⟨by rw [h]; exact hok10, colP a b V j T (bB a lb'), fb', lb', hfb11, hlb11, hf2,
          by omega, CP, colP_le V j T (bB a lb') hle, fun q hq1 hq2 => ?_⟩
        have hmono : bB a q ≤ bB a lb' := by unfold bB; omega
        have hlx : bB a lb' ≤ Bx := by simp only [Bx]; unfold bB; omega
        exact (hblk10 q (by omega) (by omega)).agree (fun i hi =>
          (colP_agree (a := a) (b := b) V j T Bx (bB a lb') hlx i (by omega)).symm)
      · exact Or.inr ⟨h, hfail⟩

end LeanHPC.Kernels.Myers
