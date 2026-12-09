/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Lane lemmas for 256-bit vectors

Reasoning principles for kernels that use the vector operators of
`LeanHPC.Vec`: lanes of packed loads and of lane-wise operations, the
`movemask(cmpeq(·,·))` equality mask and its trailing-zero count, horizontal
maxima, and the cells written by a vector store.
-/
import LeanHPC.IR.Semantics

namespace LeanHPC.IR

open Vec

theorem laneW8 : LaneW 8 := Or.inr (Or.inl rfl)
theorem laneW16 : LaneW 16 := Or.inr (Or.inr (Or.inl rfl))
theorem laneW32 : LaneW 32 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem laneW64 : LaneW 64 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-! ## Lanes -/

theorem lane_pack {w : Nat} (hw : LaneW w) (f : Nat → Nat) {j : Nat} (hj : j < 256 / w) :
    lane w (pack w f) j = BitVec.ofNat w (f j) := lane_ofLanes hw _ hj

theorem lane_map1 {w : Nat} (hw : LaneW w) (g : BitVec w → BitVec w) (a : V256) {j : Nat} (hj : j < 256 / w) :
    lane w (map1 w g a) j = g (lane w a j) := lane_ofLanes hw _ hj

theorem lane_map2 {w : Nat} (hw : LaneW w) (g : BitVec w → BitVec w → BitVec w) (a b : V256) {j : Nat}
    (hj : j < 256 / w) : lane w (map2 w g a b) j = g (lane w a j) (lane w b j) := lane_ofLanes hw _ hj

theorem lane_map3 {w : Nat} (hw : LaneW w) (g : BitVec w → BitVec w → BitVec w → BitVec w) (a b c : V256)
    {j : Nat} (hj : j < 256 / w) : lane w (map3 w g a b c) j = g (lane w a j) (lane w b j) (lane w c j) :=
  lane_ofLanes hw _ hj

theorem lane_splat (op : VSplatOp) (n : Nat) {j : Nat} (hj : j < 256 / op.width) :
    lane op.width (op.eval n) j = BitVec.ofNat op.width n := by
  have hw : LaneW op.width := by
    cases op
    · exact laneW8
    · exact laneW16
    · exact laneW32
    · exact laneW64
  exact lane_ofLanes hw _ hj

theorem lane_splat_u8 (n : Nat) {j : Nat} (hj : j < 32) : lane 8 (VSplatOp.eval .u8 n) j = BitVec.ofNat 8 n :=
  lane_splat .u8 n hj
theorem lane_splat_u16 (n : Nat) {j : Nat} (hj : j < 16) : lane 16 (VSplatOp.eval .u16 n) j = BitVec.ofNat 16 n :=
  lane_splat .u16 n hj
theorem lane_splat_u32 (n : Nat) {j : Nat} (hj : j < 8) : lane 32 (VSplatOp.eval .u32 n) j = BitVec.ofNat 32 n :=
  lane_splat .u32 n hj
theorem lane_splat_u64 (n : Nat) {j : Nat} (hj : j < 4) : lane 64 (VSplatOp.eval .u64 n) j = BitVec.ofNat 64 n :=
  lane_splat .u64 n hj

/-! ## Buffers -/

theorem vread_ofList (elt : IntTy) (xs : List Val) (i : Nat) (h : i + 256 / elt.width ≤ xs.length) :
    (Buf.ofList elt xs).vread i = some (pack elt.width (fun j => ((xs[i + j]?).map Val.toNat).getD 0)) := by
  unfold Buf.vread Buf.vlen
  simp only [Buf.ofList]
  exact ite_eq_left_of_eq_true _ _
    (eq_true ⟨h, fun j hj => by simp [List.getElem?_eq_getElem (show i + j < xs.length by omega)]⟩)

theorem vwrite_data (b : Buf) (i : Nat) (x : BitVec 256) (j : Nat) :
    (b.vwrite i x).data j =
      if i ≤ j ∧ j < i + b.vlen then some (Val.ofNat b.elt (lane b.elt.width x (j - i)).toNat) else b.data j :=
  rfl

/-- The cells written by a vector store, for a buffer of known element type. -/
theorem vwrite_data_of (b : Buf) (t : IntTy) (hb : b.elt = t) (i : Nat) (x : BitVec 256) (j : Nat) :
    (b.vwrite i x).data j =
      if i ≤ j ∧ j < i + 256 / t.width then some (Val.ofNat t (lane t.width x (j - i)).toNat) else b.data j := by
  subst hb; rfl

/-! ## Equality masks -/

/-- `movemask(cmpeq(pack f, pack g))`: bit `j` is set iff `f j ≡ g j (mod 256)`. -/
def eqMask (f g : Nat → Nat) : BitVec 32 :=
  BitVec.ofNat 32 (lanesNat 1 (fun j => BitVec.ofBool (f j % 256 == g j % 256)) 32)

theorem mask8_getLsbD7 (c : Bool) : (mask (w := 8) c).getLsbD 7 = c := by cases c <;> decide

theorem ofNat8_beq (x y : Nat) : (BitVec.ofNat 8 x == BitVec.ofNat 8 y) = (x % 256 == y % 256) := by
  rw [Bool.eq_iff_iff]
  simp [BitVec.toNat_eq]

theorem movemask_cmpeq (f g : Nat → Nat) :
    VReduceOp.eval .movemask_u8 (VBinOp.eval .cmpeq_u8 (pack 8 f) (pack 8 g)) = eqMask f g := by
  simp only [VReduceOp.eval, VBinOp.eval, eqMask]
  congr 1
  apply lanesNat_congr
  intro j hj
  rw [lane_map2 laneW8 _ _ _ (by omega), lane_pack laneW8 _ (by omega), lane_pack laneW8 _ (by omega),
    mask8_getLsbD7, ofNat8_beq]

theorem eqMask_lt (f g : Nat → Nat) :
    lanesNat 1 (fun j => BitVec.ofBool (f j % 256 == g j % 256)) 32 < 2 ^ 32 :=
  lanesNat_lt 1 (by omega) _ 32

theorem eqMask_testBit (f g : Nat → Nat) (j : Nat) :
    (eqMask f g).toNat.testBit j = (decide (j < 32) && (f j % 256 == g j % 256)) := by
  simp only [eqMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (eqMask_lt f g), testBit_lanesNat 1 (by omega),
    Nat.one_mul, Nat.div_one, Nat.mod_one]
  cases (f j % 256 == g j % 256) <;> simp

/-- All 32 bytes are equal iff the mask is all ones. -/
theorem eqMask_eq_ones (f g : Nat → Nat) :
    eqMask f g = BitVec.ofNat 32 4294967295 ↔ ∀ j < 32, f j % 256 = g j % 256 := by
  constructor
  · intro h j hj
    have := congrArg (fun x : BitVec 32 => x.toNat.testBit j) h
    simp only [eqMask_testBit] at this
    have h2 : (BitVec.ofNat 32 4294967295).toNat.testBit j = true := by
      rw [show (BitVec.ofNat 32 4294967295).toNat = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
      simpa using hj
    rw [h2] at this
    simpa [hj] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro j
    rw [eqMask_testBit, show (BitVec.ofNat 32 4294967295).toNat = 2 ^ 32 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 32
    · simp [hj, h j hj]
    · simp [hj]

/-! ## Trailing zero count -/

theorem lowestBit_eq (n j : Nat) : ∀ fuel i, i ≤ j → j < i + fuel → n.testBit j = true →
    (∀ l, i ≤ l → l < j → n.testBit l = false) → BitOp.eval.lowestBit n i fuel = j := by
  intro fuel
  induction fuel with
  | zero => intro i h1 h2; omega
  | succ fuel ih =>
    intro i h1 h2 hj hlow
    unfold BitOp.eval.lowestBit
    by_cases hij : i = j
    · subst hij; simp [hj]
    · rw [hlow i (Nat.le_refl _) (by omega)]
      exact ih (i + 1) (by omega) (by omega) hj (fun l hl1 hl2 => hlow l (by omega) hl2)

/-- `ctz64(~m)` for an equality mask `m` that is not all ones: the index of
the first unequal byte.  (The argument is the IR value `(u64)(~m)`.) -/
theorem ctz_eqMask (f g : Nat → Nat) (j0 : Nat) (hj0 : j0 < 32) (hne : f j0 % 256 ≠ g j0 % 256)
    (hmin : ∀ l < j0, f l % 256 = g l % 256) :
    BitOp.eval .ctz64 (BitVec.ofNat 64 (~~~ eqMask f g).toNat) = some (BitVec.ofNat 64 j0) := by
  have hlt : (~~~ eqMask f g).toNat < 2 ^ 64 := Nat.lt_trans (~~~ eqMask f g).isLt (by decide)
  have htb : ∀ l, (BitVec.ofNat 64 (~~~ eqMask f g).toNat).toNat.testBit l =
      (decide (l < 32) && !(decide (l < 32) && (f l % 256 == g l % 256))) := by
    intro l
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.testBit_toNat, BitVec.getLsbD_not,
      ← BitVec.testBit_toNat, eqMask_testBit]
  have hj0b : (BitVec.ofNat 64 (~~~ eqMask f g).toNat).toNat.testBit j0 = true := by
    rw [htb]; simp [hj0, hne]
  have hnz : BitVec.ofNat 64 (~~~ eqMask f g).toNat ≠ 0 := by
    intro h; rw [h] at hj0b; simp at hj0b
  simp only [BitOp.eval, hnz, ite_false]
  rw [lowestBit_eq _ j0 64 0 (Nat.zero_le _) (by omega) hj0b
    (fun l _ hl => by rw [htb]; simp [hmin l hl])]

/-! ## Horizontal maxima and signed maxima -/

theorem foldMax_congr (g g' : Nat → Nat) : ∀ n, (∀ j < n, g j = g' j) → foldMax g n = foldMax g' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [foldMax, foldMax_congr g g' n (fun j hj => h j (by omega)), h n (by omega)]

theorem le_foldMax (g : Nat → Nat) : ∀ n j, j < n → g j ≤ foldMax g n
  | 0, _, h => absurd h (by omega)
  | n + 1, j, h => by
    simp only [foldMax]
    by_cases hj : j = n
    · subst hj; omega
    · have := le_foldMax g n j (by omega); omega

theorem foldMax_le (g : Nat → Nat) (b : Nat) : ∀ n, (∀ j < n, g j ≤ b) → foldMax g n ≤ b
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    simp only [foldMax]
    have := foldMax_le g b n (fun j hj => h j (by omega))
    have := h n (by omega)
    omega

theorem maxS_toInt {w : Nat} (x y : BitVec w) : (maxS x y).toInt = max x.toInt y.toInt := by
  unfold maxS; split <;> omega

theorem addsU_toNat {w : Nat} (x y : BitVec w) :
    (addsU x y).toNat = min (x.toNat + y.toNat) (2 ^ w - 1) := by
  unfold addsU
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := Nat.one_le_two_pow (n := w)
  omega

end LeanHPC.IR
