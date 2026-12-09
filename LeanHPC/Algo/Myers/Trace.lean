/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Traceback through the DP matrix

The four cases of a traceback step at cell `(i+1, j+1)`: a match keeps the
DP value, and a deletion, insertion or substitution lowers it by one.  Which
case applies is decided from the characters and the signs of two deltas, so
a traceback needs only the bit vectors of Myers' algorithm, not the DP values.
-/
import LeanHPC.Algo.Myers.Deltas

namespace LeanHPC.Algo.Myers

open Spec

variable {α : Type} [DecidableEq α] (a b : List α)

theorem trace_match (i j : Nat) (hi : i < a.length) (hj : j < b.length) (h : a[i] = b[j]) :
    D a b (i + 1) (j + 1) = D a b i j := by
  have e := D_succ_succ a b i j hi hj
  have h1 := D_le_succ_right a b i j (by omega) hj
  have h2 := D_le_succ_left a b i j hi (by omega)
  simp only [h, ite_true] at e
  omega

theorem trace_del (i j : Nat) (h : dv a b j i = 1) : D a b i j = D a b (i + 1) j - 1 := by
  simp only [dv] at h; omega

theorem trace_ins (i j : Nat) (h : dh a b j i = 1) : D a b i j = D a b i (j + 1) - 1 := by
  simp only [dh] at h; omega

theorem trace_subst (i j : Nat) (hi : i < a.length) (hj : j < b.length) (hne : a[i] ≠ b[j])
    (hv : dv a b (j + 1) i ≠ 1) (hh : dh a b j (i + 1) ≠ 1) : D a b i j = D a b (i + 1) (j + 1) - 1 := by
  have e := D_succ_succ a b i j hi hj
  have b1 := dv_bounds a b (j + 1) i hi (by omega)
  have b2 := dh_bounds a b j (i + 1) (by omega) hj
  simp only [hne, ite_false] at e
  simp only [dv, dh] at hv hh b1 b2
  omega

end LeanHPC.Algo.Myers
