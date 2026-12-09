/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Score-based band pruning

For a threshold `k`, a cell `(i, j)` is *relevant* if
`D i j + |off i j| ≤ k`, where `off i j = (m - i) - (n - j)` is its offset from
the end diagonal.  Any alignment of cost `≤ k` only passes through relevant
cells, so an algorithm only needs to compute those exactly.

The pruned algorithm keeps, for each column, a computed region of rows
`T < i ≤ B` and a column vector `V`.  The invariant `ColP` says:

* `V` is an upper bound of `D` and is exact on relevant cells;
* every relevant row `≥ 1` lies in the region, and if `T ≥ 1`, row 0 is not relevant;
* vertical deltas of `V` lie in `{-1, 0, 1}`, and are `+1` below `B`.

Main facts:
* `pred_rel`: a relevant cell `(i, j+1)` has a relevant cell at `(i, j)` or `(i-1, j)`
  (using diagonal monotonicity `D i j ≤ D (i+1) (j+1)`).  Hence the region of the
  next column needs to grow by at most one row, and only if the bottom cell of
  the current column is relevant;
* `colP_step`: computing the next column with `colP` over `T < i ≤ Bx` and then
  shrinking the region to `T' < i ≤ B'` keeps the invariant, provided the rows
  dropped are irrelevant;
* `no_rel_far`: if some column has no relevant cell, then `D m n > k`;
* `irrel_hi`, `irrel_lo`: the two block tests used by the kernel are sound.
-/
import LeanHPC.Algo.Myers.Band

namespace LeanHPC.Algo.Myers

variable {α : Type} [DecidableEq α] (a b : List α)

/-- Offset of cell `(i, j)` from the end diagonal. -/
def off (i j : Nat) : Int := ((a.length : Int) - i) - ((b.length : Int) - j)

/-- Relevant cell for threshold `k`: `D i j + |off i j| ≤ k`. -/
def Rel (k : Int) (i j : Nat) : Prop := D a b i j + off a b i j ≤ k ∧ D a b i j - off a b i j ≤ k

/-- Diagonal monotonicity of the DP matrix. -/
theorem D_diag_mono (i j : Nat) (hi : i < a.length) (hj : j < b.length) : D a b i j ≤ D a b (i + 1) (j + 1) := by
  rw [D_succ_succ a b i j hi hj]
  have h1 := D_le_succ_right a b i j (by omega) hj
  have h2 := D_le_succ_left a b i j hi (by omega)
  split <;> simp only [Int.min_def] <;> (repeat' split) <;> omega

/-- A relevant cell has a relevant cell in the previous column, in the same row or the row above. -/
theorem pred_rel (k : Int) (i j : Nat) (hi : i ≤ a.length) (hj : j < b.length) (h : Rel a b k i (j + 1)) :
    Rel a b k i j ∨ (1 ≤ i ∧ Rel a b k (i - 1) j) := by
  obtain ⟨h1, h2⟩ := h
  unfold off at h1 h2
  by_cases ho : 1 ≤ off a b i (j + 1)
  · left
    have := D_le_succ_right a b i j hi hj
    unfold off at ho
    unfold Rel off
    constructor <;> push_cast at * <;> omega
  · unfold off at ho
    cases i with
    | zero =>
      left
      rw [D_zero_left a b _ (by omega)] at h1 h2
      unfold Rel off
      rw [D_zero_left a b _ (by omega)]
      push_cast at *
      constructor <;> omega
    | succ i =>
      right
      refine ⟨by omega, ?_⟩
      have := D_diag_mono a b i j (by omega) hj
      simp only [Nat.add_sub_cancel]
      unfold Rel off
      push_cast at *
      constructor <;> omega

/-- If `D m n ≤ k`, every column has a relevant cell. -/
theorem rel_in_every_col (k : Int) (hk : D a b a.length b.length ≤ k) :
    ∀ d, d ≤ b.length → ∃ i, i ≤ a.length ∧ Rel a b k i (b.length - d) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨a.length, Nat.le_refl _, by unfold Rel off; simp; omega⟩
  | succ d ih =>
    intro hd
    obtain ⟨i, hi, hr⟩ := ih (by omega)
    have e : b.length - d = (b.length - (d + 1)) + 1 := by omega
    rw [e] at hr
    rcases pred_rel a b k i _ hi (by omega) hr with h | ⟨h1, h⟩
    · exact ⟨i, hi, h⟩
    · exact ⟨i - 1, by omega, h⟩

/-- If some column has no relevant cell, the edit distance exceeds `k`. -/
theorem no_rel_far (k : Int) (j : Nat) (hj : j ≤ b.length) (h : ∀ i, i ≤ a.length → ¬ Rel a b k i j) :
    k < D a b a.length b.length := by
  by_cases hk : D a b a.length b.length ≤ k
  · obtain ⟨i, hi, hr⟩ := rel_in_every_col a b k hk (b.length - j) (by omega)
    rw [show b.length - (b.length - j) = j by omega] at hr
    exact absurd hr (h i hi)
  · omega

/-! ## The next column for a region `T < i ≤ B` -/

/-- Column `j + 1` from column `j` (`prev`), computing rows `T < i ≤ B`. -/
def colP (prev : Nat → Int) (j T B : Nat) : Nat → Int
  | 0 => ((j + 1 : Nat) : Int)
  | i + 1 =>
    if i + 1 ≤ T then prev (i + 1) + 1
    else if i + 1 ≤ B then min (min (colP prev j T B i + 1) (prev (i + 1) + 1)) (prev i + mc a b i j)
    else colP prev j T B i + 1

variable {a b}

theorem colP_zero (prev : Nat → Int) (j T B : Nat) : colP a b prev j T B 0 = ((j + 1 : Nat) : Int) := rfl

theorem colP_above (prev : Nat → Int) (j T B i : Nat) (h : i + 1 ≤ T) :
    colP a b prev j T B (i + 1) = prev (i + 1) + 1 := by
  simp [colP, h]

theorem colP_comp (prev : Nat → Int) (j T B i : Nat) (h1 : T < i + 1) (h2 : i + 1 ≤ B) :
    colP a b prev j T B (i + 1) =
      min (min (colP a b prev j T B i + 1) (prev (i + 1) + 1)) (prev i + mc a b i j) := by
  simp [colP, h2, show ¬ i + 1 ≤ T by omega]

theorem colP_below (prev : Nat → Int) (j T B i : Nat) (h1 : T < i + 1) (h2 : B < i + 1) :
    colP a b prev j T B (i + 1) = colP a b prev j T B i + 1 := by
  simp [colP, show ¬ i + 1 ≤ T by omega, show ¬ i + 1 ≤ B by omega]

/-- Regions agree up to the smaller bottom. -/
theorem colP_agree (prev : Nat → Int) (j T B B' : Nat) (hB : B' ≤ B) :
    ∀ i, i ≤ B' → colP a b prev j T B' i = colP a b prev j T B i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    by_cases h : i + 1 ≤ T
    · rw [colP_above _ _ _ _ _ h, colP_above _ _ _ _ _ h]
    · rw [colP_comp _ _ _ _ _ (by omega) hi, colP_comp _ _ _ _ _ (by omega) (by omega), ih (by omega)]

/-- The invariant of a column of the pruned algorithm. -/
structure ColP (k : Int) (j : Nat) (V : Nat → Int) (T B : Nat) : Prop where
  up : ∀ i, i ≤ a.length → D a b i j ≤ V i
  ex : ∀ i, i ≤ a.length → Rel a b k i j → V i = D a b i j
  reg : ∀ i, 1 ≤ i → i ≤ a.length → Rel a b k i j → T < i ∧ i ≤ B
  row0 : V 0 = j
  dv : ∀ i, i < a.length → -1 ≤ V (i + 1) - V i ∧ V (i + 1) - V i ≤ 1
  below : ∀ i, B ≤ i → i < a.length → V (i + 1) - V i = 1
  top0 : 1 ≤ T → ¬ Rel a b k 0 j
  hTB : T ≤ B
  hB : B ≤ a.length

/-- Column 0 with region `0 < i ≤ B`, where `B` covers the relevant rows. -/
theorem colP_init (k : Int) (B : Nat) (hB : B ≤ a.length)
    (hcov : ∀ i, 1 ≤ i → i ≤ a.length → Rel a b k i 0 → i ≤ B) :
    ColP (a := a) (b := b) k 0 (fun i => (i : Int)) 0 B := by
  refine ⟨fun i hi => ?_, fun i hi _ => ?_, fun i h1 h2 h3 => ⟨by omega, hcov i h1 h2 h3⟩, rfl,
    fun i _ => by push_cast; omega, fun i _ _ => by push_cast; omega, fun h => absurd h (by omega), by omega, hB⟩
  · rw [D_zero_right a b i hi]; exact Int.le_refl _
  · rw [D_zero_right a b i hi]

/-- Facts about `min (min x y) z`, in a form `omega` can use. -/
theorem min3 (x y z : Int) :
    min (min x y) z ≤ x ∧ min (min x y) z ≤ y ∧ min (min x y) z ≤ z ∧
    (min (min x y) z = x ∨ min (min x y) z = y ∨ min (min x y) z = z) := by
  simp only [Int.min_def]; split <;> split <;> omega

theorem D_rec_mc (i j : Nat) (hi : i < a.length) (hj : j < b.length) :
    D a b (i + 1) (j + 1) = min (min (D a b i (j + 1) + 1) (D a b (i + 1) j + 1)) (D a b i j + mc a b i j) := by
  rw [D_succ_succ a b i j hi hj, mc_eq a b i j hi hj]

/-- The optimal predecessor of a relevant cell is relevant. -/
theorem opt_pred (k : Int) (i j : Nat) (hi : i < a.length) (hj : j < b.length) (h : Rel a b k (i + 1) (j + 1)) :
    (D a b (i + 1) (j + 1) = D a b i (j + 1) + 1 ∧ Rel a b k i (j + 1)) ∨
    (D a b (i + 1) (j + 1) = D a b (i + 1) j + 1 ∧ Rel a b k (i + 1) j) ∨
    (D a b (i + 1) (j + 1) = D a b i j + mc a b i j ∧ Rel a b k i j) := by
  have hD := D_rec_mc (a := a) (b := b) i j hi hj
  have hm := min3 (D a b i (j + 1) + 1) (D a b (i + 1) j + 1) (D a b i j + mc a b i j)
  rw [← hD] at hm
  have hc := mc_bounds a b i j
  obtain ⟨r1, r2⟩ := h
  unfold off at r1 r2
  rcases hm.2.2.2 with e | e | e
  · left; refine ⟨e, ?_⟩; unfold Rel off; push_cast at *; constructor <;> omega
  · right; left; refine ⟨e, ?_⟩; unfold Rel off; push_cast at *; constructor <;> omega
  · right; right; refine ⟨e, ?_⟩; unfold Rel off; push_cast at *; constructor <;> omega

/-- Upper bound, exactness, deltas and coverage of the next column over `T < i ≤ Bx`. -/
theorem colP_ext (k : Int) (j : Nat) (hj : j < b.length) (V : Nat → Int) (T B Bx : Nat)
    (C : ColP (a := a) (b := b) k j V T B)
    (hBx : B ≤ Bx) (hBxm : Bx ≤ a.length) (hext : B < a.length → Rel a b k B j → B < Bx) :
    (∀ i, i ≤ a.length → D a b i (j + 1) ≤ colP a b V j T Bx i) ∧
    (∀ i, 1 ≤ i → i ≤ a.length → Rel a b k i (j + 1) → T < i ∧ i ≤ Bx) ∧
    (∀ i, i ≤ a.length → Rel a b k i (j + 1) → colP a b V j T Bx i = D a b i (j + 1)) ∧
    (∀ i, i ≤ Bx → -1 ≤ colP a b V j T Bx i - V i ∧ colP a b V j T Bx i - V i ≤ 1) ∧
    (∀ i, i < a.length → -1 ≤ colP a b V j T Bx (i + 1) - colP a b V j T Bx i ∧
      colP a b V j T Bx (i + 1) - colP a b V j T Bx i ≤ 1) := by
  have hTB := C.hTB
  -- the recurrence at a computed row, in `omega` form
  have hcomp : ∀ i, T < i + 1 → i + 1 ≤ Bx →
      let w := colP a b V j T Bx (i + 1)
      w ≤ colP a b V j T Bx i + 1 ∧ w ≤ V (i + 1) + 1 ∧ w ≤ V i + mc a b i j ∧
      (w = colP a b V j T Bx i + 1 ∨ w = V (i + 1) + 1 ∨ w = V i + mc a b i j) := by
    intro i h1 h2
    simp only
    rw [colP_comp _ _ _ _ _ h1 h2]
    exact min3 _ _ _
  -- upper bound
  have hup : ∀ i, i ≤ a.length → D a b i (j + 1) ≤ colP a b V j T Bx i := by
    intro i
    induction i with
    | zero => intro _; rw [colP_zero, D_zero_left a b _ (by omega)]; exact Int.le_refl _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := C.up (i + 1) hi
      have h3 := C.up i (by omega)
      by_cases ha : i + 1 ≤ T
      · rw [colP_above _ _ _ _ _ ha]
        have := D_succ_right_le a b (i + 1) j hi hj; omega
      · by_cases hb : i + 1 ≤ Bx
        · have hc := hcomp i (by omega) hb
          have hD := D_rec_mc (a := a) (b := b) i j (by omega) hj
          have hm := min3 (D a b i (j + 1) + 1) (D a b (i + 1) j + 1) (D a b i j + mc a b i j)
          rw [← hD] at hm
          simp only at hc
          omega
        · rw [colP_below _ _ _ _ _ (by omega) (by omega)]
          have := D_succ_left_le a b i (j + 1) (by omega) (by omega); omega
  -- coverage
  have hcov : ∀ i, 1 ≤ i → i ≤ a.length → Rel a b k i (j + 1) → T < i ∧ i ≤ Bx := by
    intro i h1 h2 h3
    rcases pred_rel a b k i j h2 hj h3 with h | ⟨_, h⟩
    · have := C.reg i h1 h2 h; omega
    · by_cases h0 : i - 1 = 0
      · rw [h0] at h
        have hT : T = 0 := by
          by_cases hT : 1 ≤ T
          · exact absurd h (C.top0 hT)
          · omega
        have : 1 ≤ Bx := by
          by_cases hB1 : 1 ≤ B
          · omega
          · have := hext (by omega) (by rw [show B = 0 by omega]; exact h); omega
        exact ⟨by omega, by omega⟩
      · have := C.reg (i - 1) (by omega) (by omega) h
        constructor
        · omega
        · by_cases hiB : i ≤ B
          · omega
          · have hiB' : i - 1 = B := by omega
            rw [hiB'] at h
            have := hext (by omega) h; omega
  -- horizontal deltas inside and above the region
  have hdh : ∀ i, i ≤ Bx → -1 ≤ colP a b V j T Bx i - V i ∧ colP a b V j T Bx i - V i ≤ 1 := by
    intro i
    induction i with
    | zero => intro _; rw [colP_zero, C.row0]; push_cast; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hv := C.dv i (by omega)
      by_cases ha : i + 1 ≤ T
      · rw [colP_above _ _ _ _ _ ha]; omega
      · have hc := hcomp i (by omega) hi
        have := mc_bounds a b i j
        simp only at hc
        omega
  -- exactness on relevant cells
  have hex : ∀ i, i ≤ a.length → Rel a b k i (j + 1) → colP a b V j T Bx i = D a b i (j + 1) := by
    intro i
    induction i with
    | zero => intro _ _; rw [colP_zero, D_zero_left a b _ (by omega)]
    | succ i ih =>
      intro hi hr
      have hcv := hcov (i + 1) (by omega) hi hr
      have hu := hup (i + 1) hi
      have hc := hcomp i hcv.1 hcv.2
      simp only at hc
      rcases opt_pred (a := a) (b := b) k i j (by omega) hj hr with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
      · have := ih (by omega) hp; omega
      · have := C.ex (i + 1) hi hp; omega
      · have := C.ex i (by omega) hp; omega
  -- vertical deltas
  have hdv : ∀ i, i < a.length → -1 ≤ colP a b V j T Bx (i + 1) - colP a b V j T Bx i ∧
      colP a b V j T Bx (i + 1) - colP a b V j T Bx i ≤ 1 := by
    intro i hi
    have hv := C.dv i hi
    by_cases ha : i + 1 ≤ T
    · rw [colP_above _ _ _ _ _ ha]
      cases i with
      | zero => rw [colP_zero, C.row0] at *; push_cast at *; omega
      | succ i => rw [colP_above _ _ _ _ _ (by omega)]; omega
    · by_cases hb : i + 1 ≤ Bx
      · have h1 := hdh i (by omega)
        have := mc_bounds a b i j
        have hc := hcomp i (by omega) hb
        simp only at hc
        omega
      · rw [colP_below _ _ _ _ _ (by omega) (by omega)]; omega
  exact ⟨hup, hcov, hex, hdh, hdv⟩

/-- **Column step of the pruned algorithm.**  The next column is computed over
`T < i ≤ Bx` (`Bx` grows the region by one row when the bottom cell is
relevant); then the region is shrunk to `T' < i ≤ B'` by dropping rows that are
irrelevant in the new column. -/
theorem colP_step (k : Int) (j : Nat) (hj : j < b.length) (V : Nat → Int) (T B Bx T' B' : Nat)
    (C : ColP (a := a) (b := b) k j V T B)
    (hBx : B ≤ Bx) (hBxm : Bx ≤ a.length) (hext : B < a.length → Rel a b k B j → B < Bx)
    (hB' : B' ≤ Bx) (hT' : T ≤ T') (hTB' : T' ≤ B')
    (hdropB : ∀ i, B' < i → i ≤ Bx → ¬ Rel a b k i (j + 1))
    (hdropT : ∀ i, 1 ≤ i → T < i → i ≤ T' → ¬ Rel a b k i (j + 1))
    (htop0 : 1 ≤ T' → ¬ Rel a b k 0 (j + 1)) :
    ColP (a := a) (b := b) k (j + 1) (colP a b V j T B') T' B' := by
  obtain ⟨hup, hcov, hex, _, hdv⟩ := colP_ext k j hj V T B Bx C hBx hBxm hext
  have hag := colP_agree (a := a) (b := b) V j T Bx B' hB'
  have hcov' : ∀ i, 1 ≤ i → i ≤ a.length → Rel a b k i (j + 1) → T' < i ∧ i ≤ B' := by
    intro i h1 h2 h3
    have := hcov i h1 h2 h3
    constructor
    · by_cases hiT : i ≤ T'
      · exact absurd h3 (hdropT i h1 this.1 hiT)
      · omega
    · by_cases hiB : i ≤ B'
      · exact hiB
      · exact absurd h3 (hdropB i (by omega) this.2)
  refine ⟨fun i hi => ?_, fun i hi hr => ?_, hcov', rfl, fun i hi => ?_, fun i h1 h2 => ?_, htop0, hTB',
    by omega⟩
  · -- upper bound: equal to the extended column up to B', then +1 per row
    induction i with
    | zero => rw [hag 0 (by omega)]; exact hup 0 hi
    | succ i ih =>
      by_cases h : i + 1 ≤ B'
      · rw [hag _ h]; exact hup _ hi
      · rw [colP_below _ _ _ _ _ (by omega) (by omega)]
        have := ih (by omega)
        have := D_succ_left_le a b i (j + 1) (by omega) (by omega); omega
  · by_cases h : i = 0
    · subst h; rw [hag 0 (by omega)]; exact hex 0 hi hr
    · have := hcov' i (by omega) hi hr
      rw [hag i this.2]; exact hex i hi hr
  · by_cases h : i + 1 ≤ B'
    · rw [hag _ h, hag _ (by omega)]; exact hdv i hi
    · rw [colP_below _ _ _ _ _ (by omega) (by omega)]; omega
  · rw [colP_below _ _ _ _ _ (by omega) (by omega)]; omega

/-- A size bound for the columns of the pruned algorithm. -/
theorem colP_le (prev : Nat → Int) (j T B : Nat) (h : ∀ i, prev i ≤ i + j) :
    ∀ i, colP a b prev j T B i ≤ i + (j + 1) := by
  intro i
  induction i with
  | zero => rw [colP_zero]; push_cast; omega
  | succ i ih =>
    by_cases ha : i + 1 ≤ T
    · rw [colP_above _ _ _ _ _ ha]; have := h (i + 1); push_cast at *; omega
    · by_cases hb : i + 1 ≤ B
      · rw [colP_comp _ _ _ _ _ (by omega) hb]
        have := min3 (colP a b prev j T B i + 1) (prev (i + 1) + 1) (prev i + mc a b i j)
        push_cast at *; omega
      · rw [colP_below _ _ _ _ _ (by omega) (by omega)]; push_cast at *; omega

/-- At the end of a round: the bottom score is exact if it is `≤ k`, and otherwise `D m n > k`. -/
theorem colP_final (k : Int) (V : Nat → Int) (T B : Nat) (C : ColP (a := a) (b := b) k b.length V T B)
    (hm : 1 ≤ a.length) :
    (B = a.length → (V a.length ≤ k → V a.length = D a b a.length b.length) ∧
      (k < V a.length → k < D a b a.length b.length)) ∧
    (B < a.length → k < D a b a.length b.length) := by
  have hrel : D a b a.length b.length ≤ k → Rel a b k a.length b.length := by
    intro h; unfold Rel off; simp; omega
  have hup := C.up a.length (Nat.le_refl _)
  refine ⟨fun _ => ⟨fun h => C.ex _ (Nat.le_refl _) (hrel (by omega)), fun h => ?_⟩, fun hB => ?_⟩
  · by_cases hk : D a b a.length b.length ≤ k
    · have := C.ex _ (Nat.le_refl _) (hrel hk); omega
    · omega
  · by_cases hk : D a b a.length b.length ≤ k
    · have := C.reg a.length hm (Nat.le_refl _) (hrel hk); omega
    · omega

/-! ## Soundness of the block tests -/

/-- In a column with vertical deltas `≤ 1`, values above a row `hi` are at least `V hi - (hi - i)`. -/
theorem lower_from_below (V : Nat → Int) (m : Nat) (hdv : ∀ i, i < m → V (i + 1) - V i ≤ 1) (hi : Nat)
    (hhi : hi ≤ m) : ∀ d, d ≤ hi → V hi - d ≤ V (hi - d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := hdv (hi - (d + 1)) (by omega)
    rw [show hi - (d + 1) + 1 = hi - d by omega] at h2
    push_cast; omega

/-- Block test `s + m + jj > k + hi + n`: no relevant row in `lo < i ≤ hi`. -/
theorem irrel_hi (k : Int) (jj : Nat) (V : Nat → Int) (hdv : ∀ i, i < a.length → V (i + 1) - V i ≤ 1)
    (hex : ∀ i, i ≤ a.length → Rel a b k i jj → V i = D a b i jj) (hi : Nat) (hhi : hi ≤ a.length)
    (htest : k + hi + b.length < V hi + a.length + jj) : ∀ i, i ≤ hi → ¬ Rel a b k i jj := by
  intro i hle hr
  have h1 := lower_from_below V a.length hdv hi hhi (hi - i) (by omega)
  rw [show hi - (hi - i) = i by omega] at h1
  have := hex i (by omega) hr
  obtain ⟨r1, _⟩ := hr
  unfold off at r1
  push_cast at *
  omega

/-- Block test `s + 2 lo + 2 + n > k + hi + m + jj`: no relevant row in `lo < i ≤ hi`. -/
theorem irrel_lo (k : Int) (jj : Nat) (V : Nat → Int) (hdv : ∀ i, i < a.length → V (i + 1) - V i ≤ 1)
    (hex : ∀ i, i ≤ a.length → Rel a b k i jj → V i = D a b i jj) (lo hi : Nat) (hhi : hi ≤ a.length)
    (htest : k + hi + a.length + jj < V hi + 2 * lo + 2 + b.length) :
    ∀ i, lo < i → i ≤ hi → ¬ Rel a b k i jj := by
  intro i hlo hle hr
  have h1 := lower_from_below V a.length hdv hi hhi (hi - i) (by omega)
  rw [show hi - (hi - i) = i by omega] at h1
  have := hex i (by omega) hr
  obtain ⟨_, r2⟩ := hr
  unfold off at r2
  push_cast at *
  omega

/-- Row 0 test: `m + 2 jj > k + n` implies that `(0, jj)` is irrelevant. -/
theorem irrel_row0 (k : Int) (jj : Nat) (hjj : jj ≤ b.length) (h2 : k + b.length < a.length + 2 * jj) : ¬ Rel a b k 0 jj := by
  intro hr
  obtain ⟨r1, _⟩ := hr
  unfold off at r1
  rw [D_zero_left a b _ hjj] at r1
  push_cast at *
  omega

end LeanHPC.Algo.Myers
