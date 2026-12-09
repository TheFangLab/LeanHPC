/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Myers/Hyyrö block step

`blockStep` is one step of the bit-parallel edit distance algorithm on a block
of `w` rows (Myers 1999, Hyyrö 2001; the formulation of Edlib's
`calculateBlock`), with the incoming horizontal delta of the block given by the
flags `hp` (= +1) and `hn` (= -1).

`blockStep_correct`: if `pv`/`mv` encode the vertical deltas of column `j` on
the rows `r+1 … r+v` of the block, `eq` encodes the matches of `b[j]` there, and
`hp`/`hn` encode the horizontal delta of row `r`, then the outputs encode the
horizontal deltas of the rows `r+1 … r+v` and the vertical deltas of column
`j+1`.  Bits at positions `≥ v` are unconstrained, and do not influence the
valid bits: no padding of the pattern is needed.

The key step is that the carry chain of the addition `(eq & pv) + pv` computes
exactly the "horizontal delta = -1" flags of all rows (`carry_eq`).
-/
import LeanHPC.Algo.Myers.Deltas

namespace LeanHPC.Algo.Myers

/-- Output of one block step: the unshifted horizontal delta flags and the new
vertical delta vectors. -/
structure BlockOut (w : Nat) where
  ph : BitVec w
  mh : BitVec w
  pv : BitVec w
  mv : BitVec w

/-- The word with only bit 0 set iff `c`. -/
def bit0 (w : Nat) (c : Bool) : BitVec w := if c then 1#w else 0#w

def blockStep {w : Nat} (pv mv eq : BitVec w) (hp hn : Bool) : BlockOut w :=
  let xv := eq ||| mv
  let eq' := eq ||| bit0 w hn
  let xh := (((eq' &&& pv) + pv) ^^^ pv) ||| eq'
  let ph := mv ||| ~~~(xh ||| pv)
  let mh := pv &&& xh
  let ph' := (ph <<< 1) ||| bit0 w hp
  let mh' := (mh <<< 1) ||| bit0 w hn
  ⟨ph, mh, mh' ||| ~~~(xv ||| ph'), ph' &&& xv⟩

section
variable {w : Nat} (pv mv eq : BitVec w) (hp hn : Bool)
theorem blockStep_ph : (blockStep pv mv eq hp hn).ph =
    mv ||| ~~~((((eq ||| bit0 w hn) &&& pv) + pv ^^^ pv ||| (eq ||| bit0 w hn)) ||| pv) := rfl
theorem blockStep_mh : (blockStep pv mv eq hp hn).mh =
    pv &&& (((eq ||| bit0 w hn) &&& pv) + pv ^^^ pv ||| (eq ||| bit0 w hn)) := rfl
theorem blockStep_pv : (blockStep pv mv eq hp hn).pv =
    ((pv &&& (((eq ||| bit0 w hn) &&& pv) + pv ^^^ pv ||| (eq ||| bit0 w hn))) <<< 1 ||| bit0 w hn) |||
      ~~~((eq ||| mv) ||| ((mv ||| ~~~((((eq ||| bit0 w hn) &&& pv) + pv ^^^ pv ||| (eq ||| bit0 w hn)) ||| pv))
        <<< 1 ||| bit0 w hp)) := rfl
theorem blockStep_mv : (blockStep pv mv eq hp hn).mv =
    ((mv ||| ~~~((((eq ||| bit0 w hn) &&& pv) + pv ^^^ pv ||| (eq ||| bit0 w hn)) ||| pv)) <<< 1 ||| bit0 w hp) &&&
      (eq ||| mv) := rfl
end

theorem getLsbD_bit0 {w : Nat} (hw : 0 < w) (c : Bool) (k : Nat) :
    (bit0 w c).getLsbD k = (c && decide (k = 0)) := by
  cases c <;> simp [bit0, hw]

/-- The sum/xor/or identity behind `Xh`. -/
theorem xh_bit (e p c : Bool) : (((e && p) ^^ (p ^^ c)) ^^ p || e) = (e || c) := by
  cases e <;> cases p <;> cases c <;> rfl

variable {α : Type} [DecidableEq α] (a b : List α)

theorem blockStep_correct {w : Nat} (hw : 0 < w) (pv mv eq : BitVec w) (hp hn : Bool)
    (j r v : Nat) (hv : v ≤ w) (hrv : r + v ≤ a.length) (hj : j < b.length)
    (hpv : ∀ k < v, pv.getLsbD k = decide (dv a b j (r + k) = 1))
    (hmv : ∀ k < v, mv.getLsbD k = decide (dv a b j (r + k) = -1))
    (heq : ∀ k (hk : k < v), eq.getLsbD k = decide (a[r + k]'(by omega) = b[j]))
    (hhp : hp = decide (dh a b j r = 1)) (hhn : hn = decide (dh a b j r = -1)) :
    ∀ k < v,
      (blockStep pv mv eq hp hn).ph.getLsbD k = decide (dh a b j (r + k + 1) = 1) ∧
      (blockStep pv mv eq hp hn).mh.getLsbD k = decide (dh a b j (r + k + 1) = -1) ∧
      (blockStep pv mv eq hp hn).pv.getLsbD k = decide (dv a b (j + 1) (r + k) = 1) ∧
      (blockStep pv mv eq hp hn).mv.getLsbD k = decide (dv a b (j + 1) (r + k) = -1) := by
  -- the bits of the intermediate words
  let eq' := eq ||| bit0 w hn
  have heq' : ∀ k, eq'.getLsbD k = (eq.getLsbD k || (hn && decide (k = 0))) := by
    intro k; simp [eq', getLsbD_bit0 hw]
  -- per-row cell facts
  have cell : ∀ k (hk : k < v),
      let dvi := dv a b j (r + k); let dhi := dh a b j (r + k)
      let e := decide (a[r + k]'(by omega) = b[j])
      let s := min (min (dhi + 1) (dvi + 1)) (if e then 0 else 1)
      dh a b j (r + k + 1) = s - dvi ∧ dv a b (j + 1) (r + k) = s - dhi ∧
      (-1 ≤ dvi ∧ dvi ≤ 1) ∧ (-1 ≤ dhi ∧ dhi ≤ 1) := by
    intro k hk
    have hc := cell_deltas a b (r + k) j (by omega) hj
    refine ⟨?_, ?_, dv_bounds a b j (r + k) (by omega) (by omega),
      dh_bounds a b j (r + k) (by omega) hj⟩
    · rw [hc.2]; simp
    · rw [hc.1]; simp
  -- horizontal "-1" flag of row r+k+1 from the cell lemma
  have mh_row : ∀ k (hk : k < v), decide (dh a b j (r + k + 1) = -1) =
      (pv.getLsbD k && (eq.getLsbD k || decide (dh a b j (r + k) = -1))) := by
    intro k hk
    obtain ⟨h1, -, hb1, hb2⟩ := cell k hk
    have := (cell_bits _ _ (decide (a[r + k]'(by omega) = b[j])) hb1 hb2).2.1
    rw [h1, hpv k hk, heq k hk]; simpa using this
  -- the carry chain computes the horizontal "-1" flags
  have carry_eq : ∀ k, k ≤ v → 0 < k →
      BitVec.carry k (eq' &&& pv) pv false = decide (dh a b j (r + k) = -1) := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk _
      rw [show r + (k + 1) = r + k + 1 by omega, BitVec.carry_succ, BitVec.getLsbD_and, heq', mh_row k (by omega)]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hhn]; cases pv.getLsbD 0 <;> cases eq.getLsbD 0 <;> simp
      · rw [ih (by omega) hpos]
        simp [show k ≠ 0 by omega]
        cases pv.getLsbD k <;> cases eq.getLsbD k <;> simp
  -- Xh = Eq | Mh_in
  have xh_eq : ∀ k (hk : k < v),
      ((((eq' &&& pv) + pv) ^^^ pv) ||| eq').getLsbD k =
        (eq.getLsbD k || decide (dh a b j (r + k) = -1)) := by
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_add (by omega), BitVec.getLsbD_and, xh_bit,
      heq']
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [hhn]
    · rw [carry_eq k (by omega) hpos]; simp [show k ≠ 0 by omega]
  -- unshifted horizontal outputs
  have hph : ∀ k (hk : k < v), (blockStep pv mv eq hp hn).ph.getLsbD k = decide (dh a b j (r + k + 1) = 1) := by
    intro k hk
    obtain ⟨h1, -, hb1, hb2⟩ := cell k hk
    have := (cell_bits _ _ (decide (a[r + k]'(by omega) = b[j])) hb1 hb2).1
    simp only [blockStep]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_or, xh_eq k hk, h1, hpv k hk, hmv k hk,
      heq k hk]
    simp only [show k < w by omega, decide_true, Bool.true_and]
    simpa using this.symm
  have hmh : ∀ k (hk : k < v), (blockStep pv mv eq hp hn).mh.getLsbD k = decide (dh a b j (r + k + 1) = -1) := by
    intro k hk
    simp only [blockStep]
    rw [BitVec.getLsbD_and, xh_eq k hk, mh_row k hk]
  -- shifted horizontal inputs: row r+k's delta
  have hph' : ∀ k (hk : k < v),
      ((blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp).getLsbD k = decide (dh a b j (r + k) = 1) := by
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_bit0 hw]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [hhp]
    · have := hph (k - 1) (by omega)
      rw [show r + (k - 1) + 1 = r + k by omega] at this
      simp [show k < w by omega, show ¬ k < 1 by omega, show k ≠ 0 by omega, this]
  have hmh' : ∀ k (hk : k < v),
      ((blockStep pv mv eq hp hn).mh <<< 1 ||| bit0 w hn).getLsbD k = decide (dh a b j (r + k) = -1) := by
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_bit0 hw]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [hhn]
    · have := hmh (k - 1) (by omega)
      rw [show r + (k - 1) + 1 = r + k by omega] at this
      simp [show k < w by omega, show ¬ k < 1 by omega, show k ≠ 0 by omega, this]
  intro k hk
  refine ⟨hph k hk, hmh k hk, ?_, ?_⟩
  · obtain ⟨-, h2, hb1, hb2⟩ := cell k hk
    have := (cell_bits _ _ (decide (a[r + k]'(by omega) = b[j])) hb1 hb2).2.2.1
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
  · obtain ⟨-, h2, hb1, hb2⟩ := cell k hk
    have := (cell_bits _ _ (decide (a[r + k]'(by omega) = b[j])) hb1 hb2).2.2.2
    have e1 := hph' k hk
    have hdef : (blockStep pv mv eq hp hn).mv =
        ((blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp) &&& (eq ||| mv) := rfl
    generalize (blockStep pv mv eq hp hn).ph <<< 1 ||| bit0 w hp = P at e1 hdef
    rw [hdef]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, e1, heq k hk, hmv k hk, h2]
    simpa using this.symm

end LeanHPC.Algo.Myers
