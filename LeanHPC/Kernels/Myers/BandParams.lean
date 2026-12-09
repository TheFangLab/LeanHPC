/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Band geometry of `lhpc_myers_band`

The block range `fbF j … lbF j` of column `j` and the derived row bounds
`topF`, `botF`, as functions of `m = |a|`, `n = |b|` and the threshold `kt`,
together with the facts the kernel proof needs: the ranges are well formed and
monotone, and they cover Ukkonen's band (`band_cover`).
-/
import LeanHPC.Algo.Myers.Band

namespace LeanHPC.Kernels.Myers

/-- Geometry of one round of the banded kernel. -/
structure Geo where
  m : Nat
  n : Nat
  kt : Nat

namespace Geo

variable (g : Geo)

def diff : Nat := if g.n ≤ g.m then g.m - g.n else g.n - g.m
def xlo : Nat := if g.m < g.n then g.n - g.m else 0
def xhi : Nat := if g.n < g.m then g.m - g.n else 0
def p : Nat := (g.kt - g.diff) / 2
def qlo : Nat := g.p + g.xlo
def qhi : Nat := g.p + g.xhi
def nb : Nat := (g.m - 1) / 64 + 1

/-- First block of column `j`. -/
def fbF (j : Nat) : Nat := (max 1 (j - g.qlo) - 1) / 64
/-- Last block of column `j`. -/
def lbF (j : Nat) : Nat := (max 1 (min g.m (j + g.qhi)) - 1) / 64
/-- Last computed row of column `j`. -/
def botF (j : Nat) : Nat := min (64 * (g.lbF j + 1)) g.m
/-- Rows `≤ topF j` of column `j` are above the computed region. -/
def topF (j : Nat) : Nat := min (64 * g.fbF j) (g.botF j)

/-- Assumptions of a round. -/
structure OK : Prop where
  pos : 0 < g.m
  kt_ge : g.diff ≤ g.kt
  bound : g.m + g.n < 2 ^ 60
  kt_lt : g.kt < 2 ^ 62

variable {g}

theorem topF_le_botF (j : Nat) : g.topF j ≤ g.botF j := Nat.min_le_right _ _

theorem lbF_mono (j : Nat) : g.lbF j ≤ g.lbF (j + 1) := by
  unfold lbF; apply Nat.div_le_div_right; omega

theorem fbF_mono (j : Nat) : g.fbF j ≤ g.fbF (j + 1) := by
  unfold fbF; apply Nat.div_le_div_right; omega

theorem botF_mono (j : Nat) : g.botF j ≤ g.botF (j + 1) := by
  have := g.lbF_mono j; unfold botF; omega

theorem lbF_lt (h : g.OK) (j : Nat) : g.lbF j < g.nb := by
  have := h.pos; unfold lbF nb; omega

theorem lb_rows (h : g.OK) (j : Nat) : 64 * g.lbF j < g.m := by
  have := h.pos; unfold lbF; omega

theorem fbF_le_lbF (h : g.OK) (j : Nat) (hj : j ≤ g.n) : g.fbF j ≤ g.lbF j := by
  have := h.pos
  unfold fbF lbF qlo qhi xlo xhi
  apply Nat.div_le_div_right
  split <;> split <;> omega

theorem topF_eq (h : g.OK) (j : Nat) (hj : j ≤ g.n) : g.topF j = 64 * g.fbF j := by
  have h1 := g.fbF_le_lbF h j hj
  have h2 := g.lb_rows h j
  unfold topF botF; omega

theorem botF_n (h : g.OK) : g.botF g.n = g.m := by
  have := h.pos
  have : min g.m (g.n + g.qhi) = g.m := by unfold qhi xhi; split <;> omega
  unfold botF lbF; rw [this]; omega

theorem botF_ge (h : g.OK) (j : Nat) : 64 * g.lbF j < g.botF j := by
  have := g.lb_rows h j; unfold botF; omega

/-- Ukkonen's band is covered by the computed region. -/
theorem band_cover (h : g.OK) (j i : Nat) (_hj1 : 1 ≤ j) (hjn : j ≤ g.n) (hi1 : 1 ≤ i) (him : i ≤ g.m)
    (h1 : ((g.m : Int) - g.n) - g.kt ≤ 2 * ((i : Int) - j))
    (h2 : 2 * ((i : Int) - j) ≤ ((g.m : Int) - g.n) + g.kt) :
    g.topF j < i ∧ i ≤ g.botF j := by
  have hk := h.kt_ge
  have hq1 : j ≤ i + g.qlo := by
    unfold qlo p xlo
    by_cases hnm : g.n ≤ g.m
    · have : g.diff = g.m - g.n := by simp [diff, hnm]
      rw [this] at hk ⊢; rw [ite_eq_right (by omega)]; omega
    · have : g.diff = g.n - g.m := by simp [diff, hnm]
      rw [this] at hk ⊢; rw [ite_eq_left (by omega)]; omega
  have hq2 : i ≤ j + g.qhi := by
    unfold qhi p xhi
    by_cases hnm : g.n ≤ g.m
    · have : g.diff = g.m - g.n := by simp [diff, hnm]
      rw [this] at hk ⊢; split <;> omega
    · have : g.diff = g.n - g.m := by simp [diff, hnm]
      rw [this] at hk ⊢; rw [ite_eq_right (by omega)]; omega
  rw [g.topF_eq h j hjn]
  unfold fbF botF lbF
  generalize g.qlo = ql at hq1
  generalize g.qhi = qh at hq2
  constructor
  · simp only [Nat.max_def]; split <;> omega
  · simp only [Nat.max_def, Nat.min_def]; (repeat' split) <;> omega

end Geo

end LeanHPC.Kernels.Myers
