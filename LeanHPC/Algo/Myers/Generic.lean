/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# The Myers/Hyyrö block step for an arbitrary DP-like matrix

`blockStep_correct_gen` generalises `blockStep_correct` from the edit-distance
matrix `D` to any integer matrix `F` (row index first) that satisfies the
unit-cost recurrence on the rows of the block and has input deltas in
`{-1, 0, 1}`.  It is used for the banded algorithm, whose matrix agrees with
`D` only on the relevant cells (`Algo.Myers.Band`).
-/
import LeanHPC.Algo.Myers.Block

namespace LeanHPC.Algo.Myers

/-- The delta form of the cell recurrence: outgoing deltas stay in `{-1,0,1}`. -/
theorem cell_out_bounds (dvi dhi : Int) (e : Bool) (hv : -1 ≤ dvi ∧ dvi ≤ 1) (hh : -1 ≤ dhi ∧ dhi ≤ 1) :
    let s := min (min (dhi + 1) (dvi + 1)) (if e then 0 else 1)
    (-1 ≤ s - dvi ∧ s - dvi ≤ 1) ∧ (-1 ≤ s - dhi ∧ s - dhi ≤ 1) := by
  intro s
  have h1 : dvi = -1 ∨ dvi = 0 ∨ dvi = 1 := by omega
  have h2 : dhi = -1 ∨ dhi = 0 ∨ dhi = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> cases e <;> decide

/-- The cell recurrence `y = min (u+1) (l+1) (x+δ)` in delta form. -/
theorem cell_alg (x u l y δ : Int) (h : y = min (min (u + 1) (l + 1)) (x + δ)) :
    let s := min (min ((u - x) + 1) ((l - x) + 1)) δ
    y - l = s - (l - x) ∧ y - u = s - (u - x) := by
  subst h
  simp only [Int.min_def]
  constructor <;> (repeat' split) <;> omega

theorem blockStep_correct_gen {w : Nat} (hw : 0 < w) (F : Nat → Nat → Int) (E : Nat → Bool)
    (pv mv eq : BitVec w) (hp hn : Bool) (j r v : Nat) (hv : v ≤ w)
    (hrec : ∀ k < v, F (r + k + 1) (j + 1) =
      min (min (F (r + k) (j + 1) + 1) (F (r + k + 1) j + 1)) (F (r + k) j + if E (r + k) then 0 else 1))
    (hdvb : ∀ k < v, -1 ≤ F (r + k + 1) j - F (r + k) j ∧ F (r + k + 1) j - F (r + k) j ≤ 1)
    (hdhb : -1 ≤ F r (j + 1) - F r j ∧ F r (j + 1) - F r j ≤ 1)
    (hpv : ∀ k < v, pv.getLsbD k = decide (F (r + k + 1) j - F (r + k) j = 1))
    (hmv : ∀ k < v, mv.getLsbD k = decide (F (r + k + 1) j - F (r + k) j = -1))
    (heq : ∀ k < v, eq.getLsbD k = E (r + k))
    (hhp : hp = decide (F r (j + 1) - F r j = 1)) (hhn : hn = decide (F r (j + 1) - F r j = -1)) :
    ∀ k < v,
      (blockStep pv mv eq hp hn).ph.getLsbD k = decide (F (r + k + 1) (j + 1) - F (r + k + 1) j = 1) ∧
      (blockStep pv mv eq hp hn).mh.getLsbD k = decide (F (r + k + 1) (j + 1) - F (r + k + 1) j = -1) ∧
      (blockStep pv mv eq hp hn).pv.getLsbD k = decide (F (r + k + 1) (j + 1) - F (r + k) (j + 1) = 1) ∧
      (blockStep pv mv eq hp hn).mv.getLsbD k = decide (F (r + k + 1) (j + 1) - F (r + k) (j + 1) = -1) := by
  -- vertical deltas of column j and horizontal deltas between columns j and j+1
  let dvF : Nat → Int := fun i => F (i + 1) j - F i j
  let dhF : Nat → Int := fun i => F i (j + 1) - F i j
  -- per-row cell facts in delta form
  have cellEq : ∀ k (hk : k < v),
      let s := min (min (dhF (r + k) + 1) (dvF (r + k) + 1)) (if E (r + k) then 0 else 1)
      dhF (r + k + 1) = s - dvF (r + k) ∧ F (r + k + 1) (j + 1) - F (r + k) (j + 1) = s - dhF (r + k) := by
    intro k hk
    have := cell_alg _ _ _ _ _ (hrec k hk)
    simp only [dvF, dhF]
    exact ⟨this.1, this.2⟩
  -- horizontal deltas stay bounded along the block
  have hdh : ∀ k, k < v → -1 ≤ dhF (r + k) ∧ dhF (r + k) ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; exact hdhb
    | succ k ih =>
      intro hk
      have h1 := (cellEq k (by omega)).1
      have hb := (cell_out_bounds (dvF (r + k)) (dhF (r + k)) (E (r + k)) (hdvb k (by omega)) (ih (by omega))).1
      rw [show r + (k + 1) = r + k + 1 by omega, h1]; exact hb
  let eq' := eq ||| bit0 w hn
  have heq' : ∀ k, eq'.getLsbD k = (eq.getLsbD k || (hn && decide (k = 0))) := by
    intro k; simp [eq', getLsbD_bit0 hw]
  have mh_row : ∀ k (hk : k < v), decide (dhF (r + k + 1) = -1) =
      (pv.getLsbD k && (eq.getLsbD k || decide (dhF (r + k) = -1))) := by
    intro k hk
    have h1 := (cellEq k hk).1
    have := (cell_bits _ _ (E (r + k)) (hdvb k hk) (hdh k hk)).2.1
    rw [h1, hpv k hk, heq k hk]; simpa using this
  have carry_eq : ∀ k, k ≤ v → 0 < k →
      BitVec.carry k (eq' &&& pv) pv false = decide (dhF (r + k) = -1) := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk _
      rw [show r + (k + 1) = r + k + 1 by omega, BitVec.carry_succ, BitVec.getLsbD_and, heq', mh_row k (by omega)]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hhn, dhF]; cases pv.getLsbD 0 <;> cases eq.getLsbD 0 <;> simp
      · rw [ih (by omega) hpos]
        simp [show k ≠ 0 by omega]
        cases pv.getLsbD k <;> cases eq.getLsbD k <;> simp
  have xh_eq : ∀ k (hk : k < v),
      ((((eq' &&& pv) + pv) ^^^ pv) ||| eq').getLsbD k =
        (eq.getLsbD k || decide (dhF (r + k) = -1)) := by
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_add (by omega), BitVec.getLsbD_and, xh_bit,
      heq']
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [hhn, dhF]
    · rw [carry_eq k (by omega) hpos]; simp [show k ≠ 0 by omega]
  have hph : ∀ k (hk : k < v), (blockStep pv mv eq hp hn).ph.getLsbD k = decide (dhF (r + k + 1) = 1) := by
    intro k hk
    have h1 := (cellEq k hk).1
    have := (cell_bits _ _ (E (r + k)) (hdvb k hk) (hdh k hk)).1
    simp only [blockStep]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_or, xh_eq k hk, h1, hpv k hk, hmv k hk,
      heq k hk]
    simp only [show k < w by omega, decide_true, Bool.true_and]
    simpa using this.symm
  have hmh : ∀ k (hk : k < v), (blockStep pv mv eq hp hn).mh.getLsbD k = decide (dhF (r + k + 1) = -1) := by
    intro k hk
    simp only [blockStep]
    rw [BitVec.getLsbD_and, xh_eq k hk, mh_row k hk]
  have hph' : ∀ k (hk : k < v),
      ((blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp).getLsbD k = decide (dhF (r + k) = 1) := by
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_bit0 hw]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [hhp, dhF]
    · have := hph (k - 1) (by omega)
      rw [show r + (k - 1) + 1 = r + k by omega] at this
      simp [show k < w by omega, show ¬ k < 1 by omega, show k ≠ 0 by omega, this]
  have hmh' : ∀ k (hk : k < v),
      ((blockStep pv mv eq hp hn).mh <<< 1 ||| bit0 w hn).getLsbD k = decide (dhF (r + k) = -1) := by
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_bit0 hw]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [hhn, dhF]
    · have := hmh (k - 1) (by omega)
      rw [show r + (k - 1) + 1 = r + k by omega] at this
      simp [show k < w by omega, show ¬ k < 1 by omega, show k ≠ 0 by omega, this]
  intro k hk
  refine ⟨hph k hk, hmh k hk, ?_, ?_⟩
  · have h2 := (cellEq k hk).2
    have := (cell_bits _ _ (E (r + k)) (hdvb k hk) (hdh k hk)).2.2.1
    have e1 := hph' k hk
    have e2 := hmh' k hk
    have hdef : (blockStep pv mv eq hp hn).pv =
        ((blockStep pv mv eq hp hn).mh <<< 1 ||| bit0 w hn) |||
          ~~~((eq ||| mv) ||| ((blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp)) := rfl
    generalize (blockStep pv mv eq hp hn).mh <<< 1 ||| bit0 w hn = M at e2 hdef
    generalize (blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp = P at e1 hdef
    rw [hdef]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, e1, e2, heq k hk, hmv k hk, h2,
      show k < w by omega, decide_true, Bool.true_and]
    simpa using this.symm
  · have h2 := (cellEq k hk).2
    have := (cell_bits _ _ (E (r + k)) (hdvb k hk) (hdh k hk)).2.2.2
    have e1 := hph' k hk
    have hdef : (blockStep pv mv eq hp hn).mv =
        ((blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp) &&& (eq ||| mv) := rfl
    generalize (blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp = P at e1 hdef
    rw [hdef]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, e1, heq k hk, hmv k hk, h2]
    simpa using this.symm

end LeanHPC.Algo.Myers
