/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Differences of the edit distance DP matrix

`D a b i j = editDist (a.take i) (b.take j)` (as an integer).  Adjacent entries
differ by at most one; this is what makes the bit-parallel (Myers/Hyyrö)
encoding of a column by two bit vectors `Pv`/`Mv` possible.

* `dv a b j i = D (i+1) j - D i j`  — vertical delta at row `i+1` of column `j`
* `dh a b j i = D i (j+1) - D i j`  — horizontal delta at row `i` of column `j+1`
-/
import LeanHPC.Spec.EditDistance

namespace LeanHPC.Algo.Myers

open Spec

variable {α : Type} [DecidableEq α] (a b : List α)

/-- The DP matrix as integers. -/
def D (i j : Nat) : Int := (dpMat a b i j : Int)

def dv (j i : Nat) : Int := D a b (i + 1) j - D a b i j
def dh (j i : Nat) : Int := D a b i (j + 1) - D a b i j

theorem D_zero_left (j : Nat) (hj : j ≤ b.length) : D a b 0 j = j := by
  simp [D, dpMat_zero_left a b j hj]

theorem D_zero_right (i : Nat) (hi : i ≤ a.length) : D a b i 0 = i := by
  simp [D, dpMat_zero_right a b i hi]

theorem D_succ_succ (i j : Nat) (hi : i < a.length) (hj : j < b.length) :
    D a b (i + 1) (j + 1) =
      min (min (D a b i (j + 1) + 1) (D a b (i + 1) j + 1))
        (D a b i j + if a[i] = b[j] then 0 else 1) := by
  have h := dpMat_succ_succ a b i j hi hj
  simp only [D]
  split <;> simp_all <;> omega

theorem D_succ_left_le (i j : Nat) (hi : i < a.length) (hj : j ≤ b.length) :
    D a b (i + 1) j ≤ D a b i j + 1 := by
  cases j with
  | zero => rw [D_zero_right a b _ (by omega), D_zero_right a b _ (by omega)]; omega
  | succ j => rw [D_succ_succ a b i j hi (by omega)]; omega

theorem D_succ_right_le (i j : Nat) (hi : i ≤ a.length) (hj : j < b.length) :
    D a b i (j + 1) ≤ D a b i j + 1 := by
  cases i with
  | zero => rw [D_zero_left a b _ (by omega), D_zero_left a b _ (by omega)]; omega
  | succ i => rw [D_succ_succ a b i j (by omega) hj]; omega

theorem D_le_succ_left (i j : Nat) (hi : i < a.length) (hj : j ≤ b.length) :
    D a b i j ≤ D a b (i + 1) j + 1 := by
  induction j with
  | zero => rw [D_zero_right a b _ (by omega), D_zero_right a b _ (by omega)]; omega
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := D_succ_right_le a b i j (by omega) (by omega)
    have := D_succ_succ a b i j hi (by omega)
    split at this <;> omega

theorem D_le_succ_right (i j : Nat) (hi : i ≤ a.length) (hj : j < b.length) :
    D a b i j ≤ D a b i (j + 1) + 1 := by
  induction i with
  | zero => rw [D_zero_left a b _ (by omega), D_zero_left a b _ (by omega)]; omega
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := D_succ_left_le a b i j (by omega) (by omega)
    have := D_succ_succ a b i j (by omega) hj
    split at this <;> omega

theorem dv_bounds (j i : Nat) (hi : i < a.length) (hj : j ≤ b.length) :
    -1 ≤ dv a b j i ∧ dv a b j i ≤ 1 := by
  have := D_succ_left_le a b i j hi hj
  have := D_le_succ_left a b i j hi hj
  simp only [dv]; omega

theorem dh_bounds (j i : Nat) (hi : i ≤ a.length) (hj : j < b.length) :
    -1 ≤ dh a b j i ∧ dh a b j i ≤ 1 := by
  have := D_succ_right_le a b i j hi hj
  have := D_le_succ_right a b i j hi hj
  simp only [dh]; omega

/-- Top boundary: the horizontal delta in row 0 is `+1`. -/
theorem dh_zero (j : Nat) (hj : j < b.length) : dh a b j 0 = 1 := by
  simp only [dh]; rw [D_zero_left a b _ (by omega), D_zero_left a b _ (by omega)]; omega

/-- Left boundary: the vertical deltas of column 0 are `+1`. -/
theorem dv_zero (i : Nat) (hi : i < a.length) : dv a b 0 i = 1 := by
  simp only [dv]; rw [D_zero_right a b _ (by omega), D_zero_right a b _ (by omega)]; omega

/-- The cell recurrence in delta form: with `s = min (dh+1) (dv+1) δ`, the
outgoing deltas are `s - dh` (vertical, next column) and `s - dv`
(horizontal, next row). -/
theorem cell_deltas (i j : Nat) (hi : i < a.length) (hj : j < b.length) :
    let s := min (min (dh a b j i + 1) (dv a b j i + 1)) (if a[i] = b[j] then 0 else 1)
    dv a b (j + 1) i = s - dh a b j i ∧ dh a b j (i + 1) = s - dv a b j i := by
  have := D_succ_succ a b i j hi hj
  simp only [dv, dh]
  split at this <;> simp_all <;> omega

/-- Bit-level cell lemma (finite check): the Boolean formulas of Myers'
algorithm compute the signs of the outgoing deltas. -/
theorem cell_bits (dvi dhi : Int) (eq : Bool) (hv : -1 ≤ dvi ∧ dvi ≤ 1) (hh : -1 ≤ dhi ∧ dhi ≤ 1) :
    let s := min (min (dhi + 1) (dvi + 1)) (if eq then 0 else 1)
    let Pv := decide (dvi = 1); let Mv := decide (dvi = -1)
    let Ph := decide (dhi = 1); let Mh := decide (dhi = -1)
    let Xv := eq || Mv; let Xh := eq || Mh
    decide (s - dvi = 1) = (Mv || !(Xh || Pv)) ∧
    decide (s - dvi = -1) = (Pv && Xh) ∧
    decide (s - dhi = 1) = (Mh || !(Xv || Ph)) ∧
    decide (s - dhi = -1) = (Ph && Xv) := by
  have h1 : dvi = -1 ∨ dvi = 0 ∨ dvi = 1 := by omega
  have h2 : dhi = -1 ∨ dhi = 0 ∨ dhi = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> cases eq <;> decide

end LeanHPC.Algo.Myers
