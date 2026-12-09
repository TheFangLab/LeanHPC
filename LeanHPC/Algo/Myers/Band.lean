/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# The banded DP matrix

For row bounds `top j < i ≤ bot j` of the *computed region* of each column,
`BE a b top bot j i` is the matrix computed by the banded Myers algorithm:

* row 0 is `j` and column 0 is `i` (as in `D`);
* rows `1 … top (j+1)` of column `j+1` take horizontal delta `+1`
  (the algorithm feeds `hin = +1` into the first computed block);
* rows `top (j+1) < i ≤ bot (j+1)` follow the unit-cost recurrence;
* rows below `bot (j+1)` take vertical delta `+1` (fresh blocks hold `pv = ~0`).

Main facts:
* `BE_deltas`: all deltas are in `{-1, 0, 1}` (given that `bot` is monotone and
  `top ≤ bot`), so the bit-parallel block step applies (`blockStep_correct_gen`);
* `D_le_BE`: `BE` is an upper bound of the DP matrix `D`;
* `BE_le_D`: `BE = D` on every *relevant* cell `D i j + |Δ - (i - j)| ≤ k`
  (`Δ = |a| - |b|`), provided all band cells `|i - j| + |Δ - (i - j)| ≤ k` are
  computed;
* `BE_final`: hence if `D(m, n) ≤ k` the algorithm returns `D(m, n)`, and in all
  cases it returns an upper bound, so a result `≤ k` is exact.
-/
import LeanHPC.Algo.Myers.Generic

namespace LeanHPC.Algo.Myers

variable {α : Type} [DecidableEq α] (a b : List α) (top bot : Nat → Nat)

/-- Mismatch cost of row `i` (0-based) against column `j`. -/
def mc (i j : Nat) : Int := if a[i]? = b[j]? then 0 else 1

theorem mc_bounds (i j : Nat) : 0 ≤ mc a b i j ∧ mc a b i j ≤ 1 := by
  unfold mc; split <;> omega

theorem mc_eq (i j : Nat) (hi : i < a.length) (hj : j < b.length) :
    mc a b i j = if a[i] = b[j] then 0 else 1 := by
  simp [mc, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

/-- Column `j + 1` of the banded matrix from column `j` (`prev`). -/
def colNext (prev : Nat → Int) (j : Nat) : Nat → Int
  | 0 => ((j + 1 : Nat) : Int)
  | i + 1 =>
    if i + 1 ≤ top (j + 1) then prev (i + 1) + 1
    else if i + 1 ≤ bot (j + 1) then
      min (min (colNext prev j i + 1) (prev (i + 1) + 1)) (prev i + mc a b i j)
    else colNext prev j i + 1

/-- The banded matrix, column first: `BE j i` is row `i` of column `j`. -/
def BE : Nat → Nat → Int
  | 0, i => i
  | j + 1, i => colNext a b top bot (BE j) j i

theorem BE_zero (i : Nat) : BE a b top bot 0 i = i := rfl

theorem BE_row0 (j : Nat) : BE a b top bot j 0 = j := by
  cases j <;> rfl

theorem BE_above (j i : Nat) (h : i + 1 ≤ top (j + 1)) :
    BE a b top bot (j + 1) (i + 1) = BE a b top bot j (i + 1) + 1 := by
  simp [BE, colNext, h]

theorem BE_comp (j i : Nat) (h1 : top (j + 1) < i + 1) (h2 : i + 1 ≤ bot (j + 1)) :
    BE a b top bot (j + 1) (i + 1) =
      min (min (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1)) (BE a b top bot j i + mc a b i j) := by
  simp [BE, colNext, h2, show ¬ i + 1 ≤ top (j + 1) by omega]

theorem BE_below (j i : Nat) (h1 : top (j + 1) < i + 1) (h2 : bot (j + 1) < i + 1) :
    BE a b top bot (j + 1) (i + 1) = BE a b top bot (j + 1) i + 1 := by
  simp [BE, colNext, show ¬ i + 1 ≤ top (j + 1) by omega, show ¬ i + 1 ≤ bot (j + 1) by omega]

/-- Above the computed region the horizontal delta is `+1` (including row 0). -/
theorem BE_dh_above (j i : Nat) (h : i ≤ top (j + 1)) :
    BE a b top bot (j + 1) i = BE a b top bot j i + 1 := by
  cases i with
  | zero => rw [BE_row0, BE_row0]; omega
  | succ i => exact BE_above a b top bot j i h

/-- Below the computed region (of a column with `top ≤ bot`) the vertical delta is `+1`. -/
theorem BE_dv_below (htb : ∀ j, top j ≤ bot j) (j i : Nat) (h : bot j < i + 1) :
    BE a b top bot j (i + 1) = BE a b top bot j i + 1 := by
  cases j with
  | zero => simp [BE_zero]
  | succ j => exact BE_below a b top bot j i (by have := htb (j + 1); omega) h

theorem mc_ite (i j : Nat) : mc a b i j = if decide (a[i]? = b[j]?) then 0 else 1 := by
  simp [mc]

/-- One column of deltas: if column `j` has bounded vertical deltas, then the
horizontal deltas between columns `j` and `j+1` and the vertical deltas of
column `j+1` are bounded. -/
theorem BE_col_deltas (htb : ∀ j, top j ≤ bot j) (hbot : ∀ j, bot j ≤ bot (j + 1)) (j : Nat)
    (hv : ∀ i, -1 ≤ BE a b top bot j (i + 1) - BE a b top bot j i ∧
               BE a b top bot j (i + 1) - BE a b top bot j i ≤ 1) :
    (∀ i, -1 ≤ BE a b top bot (j + 1) i - BE a b top bot j i ∧
          BE a b top bot (j + 1) i - BE a b top bot j i ≤ 1) ∧
    (∀ i, -1 ≤ BE a b top bot (j + 1) (i + 1) - BE a b top bot (j + 1) i ∧
          BE a b top bot (j + 1) (i + 1) - BE a b top bot (j + 1) i ≤ 1) := by
  have hdh : ∀ i, -1 ≤ BE a b top bot (j + 1) i - BE a b top bot j i ∧
      BE a b top bot (j + 1) i - BE a b top bot j i ≤ 1 := by
    intro i
    induction i with
    | zero => rw [BE_row0, BE_row0]; omega
    | succ i ih =>
      by_cases h1 : i + 1 ≤ top (j + 1)
      · rw [BE_above a b top bot j i h1]; omega
      by_cases h2 : i + 1 ≤ bot (j + 1)
      · have e := BE_comp a b top bot j i (by omega) h2
        rw [mc_ite] at e
        have := cell_alg _ _ _ _ _ e
        have hb := cell_out_bounds _ _ (decide (a[i]? = b[j]?)) (hv i) ih
        rw [this.1]; exact hb.1
      · rw [BE_below a b top bot j i (by omega) (by omega),
          BE_dv_below a b top bot htb j i (by have := hbot j; omega)]
        omega
  refine ⟨hdh, fun i => ?_⟩
  by_cases h1 : i + 1 ≤ top (j + 1)
  · rw [BE_above a b top bot j i h1, BE_dh_above a b top bot j i (by omega)]
    have := hv i; omega
  by_cases h2 : i + 1 ≤ bot (j + 1)
  · have e := BE_comp a b top bot j i (by omega) h2
    rw [mc_ite] at e
    have := cell_alg _ _ _ _ _ e
    have hb := cell_out_bounds _ _ (decide (a[i]? = b[j]?)) (hv i) (hdh i)
    rw [this.2]; exact hb.2
  · rw [BE_below a b top bot j i (by omega) (by omega)]; omega

/-- All deltas of the banded matrix are in `{-1, 0, 1}`. -/
theorem BE_deltas (htb : ∀ j, top j ≤ bot j) (hbot : ∀ j, bot j ≤ bot (j + 1)) (j : Nat) :
    (∀ i, -1 ≤ BE a b top bot j (i + 1) - BE a b top bot j i ∧
          BE a b top bot j (i + 1) - BE a b top bot j i ≤ 1) ∧
    (∀ i, -1 ≤ BE a b top bot (j + 1) i - BE a b top bot j i ∧
          BE a b top bot (j + 1) i - BE a b top bot j i ≤ 1) := by
  induction j with
  | zero =>
    have hv : ∀ i, -1 ≤ BE a b top bot 0 (i + 1) - BE a b top bot 0 i ∧
        BE a b top bot 0 (i + 1) - BE a b top bot 0 i ≤ 1 := fun i => by
      rw [BE_zero, BE_zero]; push_cast; omega
    exact ⟨hv, (BE_col_deltas a b top bot htb hbot 0 hv).1⟩
  | succ j ih =>
    have hv := (BE_col_deltas a b top bot htb hbot j ih.1).2
    exact ⟨hv, (BE_col_deltas a b top bot htb hbot (j + 1) hv).1⟩

/-! ## Comparison with the DP matrix -/

/-- `BE` is an upper bound of the DP matrix. -/
theorem D_le_BE (j : Nat) (hj : j ≤ b.length) :
    ∀ i, i ≤ a.length → D a b i j ≤ BE a b top bot j i := by
  induction j with
  | zero => intro i hi; rw [D_zero_right a b i hi, BE_zero]; exact Int.le_refl _
  | succ j ih =>
    intro i
    induction i with
    | zero => intro _; rw [D_zero_left a b _ hj, BE_row0]; exact Int.le_refl _
    | succ i ihi =>
      intro hi
      by_cases h1 : i + 1 ≤ top (j + 1)
      · rw [BE_above a b top bot j i h1]
        have := D_succ_right_le a b (i + 1) j hi (by omega)
        have := ih (by omega) (i + 1) hi
        omega
      by_cases h2 : i + 1 ≤ bot (j + 1)
      · rw [BE_comp a b top bot j i (by omega) h2, D_succ_succ a b i j (by omega) (by omega),
          mc_eq a b i j (by omega) (by omega)]
        have := ihi (by omega)
        have := ih (by omega) (i + 1) hi
        have := ih (by omega) i (by omega)
        simp only [Int.min_def]; (repeat' split) <;> omega
      · rw [BE_below a b top bot j i (by omega) (by omega)]
        have := D_succ_left_le a b i (j + 1) (by omega) hj
        have := ihi (by omega)
        omega

/-- `BE j i ≤ i + j`. -/
theorem BE_le_add (j : Nat) : ∀ i, BE a b top bot j i ≤ i + j := by
  induction j with
  | zero => intro i; simp [BE_zero]
  | succ j ih =>
    intro i
    induction i with
    | zero => rw [BE_row0]; omega
    | succ i ihi =>
      by_cases h1 : i + 1 ≤ top (j + 1)
      · rw [BE_above a b top bot j i h1]; have := ih (i + 1); omega
      by_cases h2 : i + 1 ≤ bot (j + 1)
      · rw [BE_comp a b top bot j i (by omega) h2]
        have := ih (i + 1)
        have := Int.min_le_left (min (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1))
          (BE a b top bot j i + mc a b i j)
        have := Int.min_le_right (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1)
        omega
      · rw [BE_below a b top bot j i (by omega) (by omega)]; omega

/-- `|i - j| ≤ D i j`. -/
theorem D_ge_diff (j : Nat) (hj : j ≤ b.length) :
    ∀ i, i ≤ a.length → (i : Int) - j ≤ D a b i j ∧ (j : Int) - i ≤ D a b i j := by
  induction j with
  | zero => intro i hi; rw [D_zero_right a b i hi]; omega
  | succ j ih =>
    intro i
    induction i with
    | zero => intro _; rw [D_zero_left a b _ hj]; omega
    | succ i ihi =>
      intro hi
      rw [D_succ_succ a b i j (by omega) (by omega)]
      have h1 := ihi (by omega)
      have h2 := ih (by omega) (i + 1) hi
      have h3 := ih (by omega) i (by omega)
      simp only [Int.min_def]; (repeat' split) <;> omega

/-- **Band exactness.**  If every band cell of the columns `1 … n` is computed,
then `BE` agrees with `D` on every relevant cell. -/
theorem BE_le_D (k : Int)
    (hband : ∀ j i, 1 ≤ j → j ≤ b.length → 1 ≤ i → i ≤ a.length →
      ((a.length : Int) - b.length) - k ≤ 2 * ((i : Int) - j) →
      2 * ((i : Int) - j) ≤ ((a.length : Int) - b.length) + k →
      top j < i ∧ i ≤ bot j)
    (j : Nat) (hj : j ≤ b.length) :
    ∀ i, i ≤ a.length →
      D a b i j + (((a.length : Int) - b.length) - ((i : Int) - j)) ≤ k →
      D a b i j - (((a.length : Int) - b.length) - ((i : Int) - j)) ≤ k →
      BE a b top bot j i ≤ D a b i j := by
  induction j with
  | zero => intro i hi _ _; rw [D_zero_right a b i hi, BE_zero]; exact Int.le_refl _
  | succ j ih =>
    intro i
    induction i with
    | zero => intro _ _ _; rw [D_zero_left a b _ hj, BE_row0]; exact Int.le_refl _
    | succ i ihi =>
      intro hi r1 r2
      have hd := D_ge_diff a b (j + 1) hj (i + 1) hi
      obtain ⟨hb1, hb2⟩ := hband (j + 1) (i + 1) (by omega) hj (by omega) hi (by omega) (by omega)
      rw [BE_comp a b top bot j i (by omega) hb2]
      have hrec := D_succ_succ a b i j (by omega) (by omega)
      rw [← mc_eq a b i j (by omega) (by omega)] at hrec
      have hmc := mc_bounds a b i j
      -- which predecessor attains the minimum
      have hmin : D a b (i + 1) (j + 1) = D a b i (j + 1) + 1 ∨
          D a b (i + 1) (j + 1) = D a b (i + 1) j + 1 ∨
          D a b (i + 1) (j + 1) = D a b i j + mc a b i j := by
        rw [hrec]; simp only [Int.min_def]; (repeat' split) <;> omega
      have m1 := Int.min_le_left (min (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1))
        (BE a b top bot j i + mc a b i j)
      have m2 := Int.min_le_right (min (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1))
        (BE a b top bot j i + mc a b i j)
      have m3 := Int.min_le_left (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1)
      have m4 := Int.min_le_right (BE a b top bot (j + 1) i + 1) (BE a b top bot j (i + 1) + 1)
      rcases hmin with h | h | h
      · have := ihi (by omega) (by push_cast at r1 ⊢; omega) (by push_cast at r2 ⊢; omega)
        omega
      · have := ih (by omega) (i + 1) hi (by push_cast at r1 ⊢; omega) (by push_cast at r2 ⊢; omega)
        omega
      · have := ih (by omega) i (by omega) (by push_cast at r1 ⊢; omega) (by push_cast at r2 ⊢; omega)
        omega

/-- **Result of one round.**  The banded score `BE n m` is an upper bound of
the edit distance, and equals it when the edit distance is at most `k`
(given that the band of threshold `k` is computed). -/
theorem BE_final (k : Int)
    (hband : ∀ j i, 1 ≤ j → j ≤ b.length → 1 ≤ i → i ≤ a.length →
      ((a.length : Int) - b.length) - k ≤ 2 * ((i : Int) - j) →
      2 * ((i : Int) - j) ≤ ((a.length : Int) - b.length) + k →
      top j < i ∧ i ≤ bot j) :
    D a b a.length b.length ≤ BE a b top bot b.length a.length ∧
    (D a b a.length b.length ≤ k → BE a b top bot b.length a.length = D a b a.length b.length) := by
  have h1 := D_le_BE a b top bot b.length (Nat.le_refl _) a.length (Nat.le_refl _)
  refine ⟨h1, fun hk => ?_⟩
  have := BE_le_D a b top bot k hband b.length (Nat.le_refl _) a.length (Nat.le_refl _)
    (by omega) (by omega)
  omega

end LeanHPC.Algo.Myers
