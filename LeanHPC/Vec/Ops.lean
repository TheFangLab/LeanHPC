/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# 256-bit vector values and the table of vector operators

A vector is a `BitVec 256`.  Lane `j` of width `w` is bits `[w j, w j + w)`
(lane 0 is the least significant one, as in x86 and in little-endian memory).

The operators are grouped into small enumerations (`VSplatOp`, `VUnOp`,
`VBinOp`, `VTernOp`, `VReduceOp`).  Each has exactly one semantic function
here, which is used **both** by the Core IR and by MiniC: the compiler
correctness proof for vector expressions is therefore independent of the
operator, and adding an operator needs no new compiler proof.  The C
implementation of every operator (`leanhpc_intrinsics.h`) is trusted to match
this table (see `docs/TCB.md`).

This file depends only on Lean core.
-/

namespace LeanHPC.Vec

abbrev V256 := BitVec 256

/-! ## Lanes -/

/-- Lane `j` of width `w`. -/
def lane (w : Nat) (x : V256) (j : Nat) : BitVec w := BitVec.ofNat w (x.toNat >>> (w * j))

/-- The natural number whose lanes `0 … n-1` (width `w`) are `f 0, …, f (n-1)`. -/
def lanesNat (w : Nat) (f : Nat → BitVec w) : Nat → Nat
  | 0 => 0
  | n + 1 => lanesNat w f n ||| ((f n).toNat <<< (w * n))

/-- The vector with lanes `f 0, f 1, …` (`256 / w` lanes of width `w`). -/
def ofLanes (w : Nat) (f : Nat → BitVec w) : V256 := BitVec.ofNat 256 (lanesNat w f (256 / w))

theorem testBit_lanesNat (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ n b, (lanesNat w f n).testBit b = (decide (b < w * n) && (f (b / w)).toNat.testBit (b % w)) := by
  intro n
  induction n with
  | zero => intro b; simp [lanesNat]
  | succ n ih =>
    intro b
    simp only [lanesNat, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
    by_cases h1 : b < w * n
    · have h2 : b < w * (n + 1) := by rw [Nat.mul_succ]; omega
      have h3 : ¬ b ≥ w * n := by omega
      simp [h1, h2, h3]
    · by_cases h2 : b < w * (n + 1)
      · have hq : b / w = n := by
          apply Nat.div_eq_of_lt_le
          · rw [Nat.mul_comm]; omega
          · rw [Nat.succ_mul, Nat.mul_comm]; omega
        have hr : b % w = b - w * n := by
          have := Nat.div_add_mod b w
          rw [hq] at this; omega
        simp [h1, h2, show b ≥ w * n by omega, hq, hr]
      · have hlt : (f n).toNat < 2 ^ (b - w * n) := by
          have := (f n).isLt
          have hwb : w ≤ b - w * n := by rw [Nat.mul_succ] at h2; omega
          exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hwb)
        simp [h1, h2, Nat.testBit_lt_two_pow hlt]

theorem lanesNat_lt (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) (n : Nat) : lanesNat w f n < 2 ^ (w * n) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_lanesNat w hw]
  simp; omega

/-- Lane widths of 256-bit vectors. -/
def LaneW (w : Nat) : Prop := w = 1 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

theorem LaneW.pos {w : Nat} (h : LaneW w) : 0 < w := by rcases h with h | h | h | h | h <;> omega

theorem LaneW.mul {w : Nat} (h : LaneW w) : w * (256 / w) = 256 := by
  rcases h with h | h | h | h | h <;> subst h <;> rfl

theorem lane_toNat (w : Nat) (x : V256) (j : Nat) : (lane w x j).toNat = (x.toNat >>> (w * j)) % 2 ^ w := by
  simp [lane]

theorem lane_lanesNat {w : Nat} (hw : 0 < w) (f : Nat → BitVec w) {n j : Nat} (hj : j < n) :
    BitVec.ofNat w (lanesNat w f n >>> (w * j)) = f j := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_lanesNat w hw]
  by_cases hi : i < w
  · have h1 : w * j + i < w * n := by
      have := Nat.mul_le_mul_left w (show j + 1 ≤ n from hj)
      rw [Nat.mul_succ] at this; omega
    have h2 : (w * j + i) / w = j := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hi]; omega
    have h3 : (w * j + i) % w = i := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp [hi, h1, h2, h3]
  · have hlt : (f j).toNat < 2 ^ i := Nat.lt_of_lt_of_le (f j).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

/-- **Lane extraction**: lane `j` of `ofLanes w f` is `f j`. -/
theorem lane_ofLanes {w : Nat} (hw : LaneW w) (f : Nat → BitVec w) {j : Nat} (hj : j < 256 / w) :
    lane w (ofLanes w f) j = f j := by
  have hlt := lanesNat_lt w hw.pos f (256 / w)
  rw [hw.mul] at hlt
  simp only [lane, ofLanes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact lane_lanesNat hw.pos f hj

/-- A vector is determined by its lanes. -/
theorem ext_lanes {w : Nat} (hw : LaneW w) {x y : V256} (h : ∀ j < 256 / w, lane w x j = lane w y j) : x = y := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 256
  · have hj : b / w < 256 / w := by
      apply Nat.div_lt_of_lt_mul; rw [hw.mul]; exact hb
    have := congrArg (fun v : BitVec w => v.toNat.testBit (b % w)) (h (b / w) hj)
    simp only [lane_toNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.mod_lt b hw.pos, decide_true, Bool.true_and] at this
    rwa [Nat.div_add_mod] at this
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## Lane-wise helpers -/

def map1 (w : Nat) (g : BitVec w → BitVec w) (a : V256) : V256 := ofLanes w (fun j => g (lane w a j))
def map2 (w : Nat) (g : BitVec w → BitVec w → BitVec w) (a b : V256) : V256 :=
  ofLanes w (fun j => g (lane w a j) (lane w b j))
def map3 (w : Nat) (g : BitVec w → BitVec w → BitVec w → BitVec w) (a b c : V256) : V256 :=
  ofLanes w (fun j => g (lane w a j) (lane w b j) (lane w c j))

/-- Unsigned saturating addition / subtraction. -/
def addsU {w : Nat} (x y : BitVec w) : BitVec w := BitVec.ofNat w (min (x.toNat + y.toNat) (2 ^ w - 1))
def subsU {w : Nat} (x y : BitVec w) : BitVec w := BitVec.ofNat w (x.toNat - y.toNat)
def maxU {w : Nat} (x y : BitVec w) : BitVec w := if x.toNat ≤ y.toNat then y else x
def minU {w : Nat} (x y : BitVec w) : BitVec w := if x.toNat ≤ y.toNat then x else y
def maxS {w : Nat} (x y : BitVec w) : BitVec w := if x.toInt ≤ y.toInt then y else x
def minS {w : Nat} (x y : BitVec w) : BitVec w := if x.toInt ≤ y.toInt then x else y
/-- All-ones / all-zeros mask. -/
def mask {w : Nat} (c : Bool) : BitVec w := if c then BitVec.allOnes w else 0
/-- Saturation of an integer to the signed 16-bit range. -/
def sat16 (v : Int) : BitVec 16 := BitVec.ofInt 16 (max (-32768) (min v 32767))

/-! ## Operator tables -/

/-- Broadcast a scalar to every lane. -/
inductive VSplatOp where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr, Inhabited

/-- Lane width (= scalar width) of a broadcast. -/
def VSplatOp.width : VSplatOp → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64

def VSplatOp.eval (op : VSplatOp) (n : Nat) : V256 :=
  ofLanes op.width (fun _ => BitVec.ofNat op.width n)

inductive VUnOp where
  /-- shift the whole vector up by one byte lane (lane `j` ← lane `j-1`, lane 0 ← 0) -/
  | shiftl1_u8
  /-- the same with 16-bit lanes -/
  | shiftl1_u16
  /-- the same with 32-bit lanes -/
  | shiftl1_u32
  /-- reverse the eight 32-bit lanes (lane `j` ← lane `7 - j`) -/
  | rev_u32
  deriving DecidableEq, Repr, Inhabited

def VUnOp.eval : VUnOp → V256 → V256
  | .shiftl1_u8, a => ofLanes 8 (fun j => if j = 0 then 0 else lane 8 a (j - 1))
  | .shiftl1_u16, a => ofLanes 16 (fun j => if j = 0 then 0 else lane 16 a (j - 1))
  | .shiftl1_u32, a => ofLanes 32 (fun j => if j = 0 then 0 else lane 32 a (j - 1))
  | .rev_u32, a => ofLanes 32 (fun j => lane 32 a (7 - j))

inductive VBinOp where
  | and | or | andnot | xor
  | adds_u8 | subs_u8 | max_u8 | min_u8
  | adds_u16 | subs_u16 | max_u16 | cmpeq_u16
  | add_i8 | sub_i8 | max_i8 | min_i8 | cmpgt_i8 | cmpeq_u8
  | add_i32 | sub_i32 | max_i32 | min_i32 | cmpgt_i32 | cmpeq_i32
  | shuffle_u8
  | maddubs_u8i8 | madd_i16
  deriving DecidableEq, Repr, Inhabited

/-- `shuffle_u8 a b`: within each 128-bit half, byte `j` is `a[b[j] & 15]` of that
half, or 0 if bit 7 of `b[j]` is set (x86 `vpshufb`). -/
def shuffleU8 (a b : V256) : V256 :=
  ofLanes 8 (fun j =>
    let c := lane 8 b j
    if c.getLsbD 7 then 0 else lane 8 a (16 * (j / 16) + c.toNat % 16))

def VBinOp.eval : VBinOp → V256 → V256 → V256
  | .and, a, b => map2 64 (· &&& ·) a b
  | .or, a, b => map2 64 (· ||| ·) a b
  -- `(~a) & b`, as x86 `vpandn`
  | .andnot, a, b => map2 64 (fun x y => (~~~x) &&& y) a b
  | .xor, a, b => map2 64 (· ^^^ ·) a b
  | .adds_u8, a, b => map2 8 addsU a b
  | .subs_u8, a, b => map2 8 subsU a b
  | .max_u8, a, b => map2 8 maxU a b
  | .min_u8, a, b => map2 8 minU a b
  | .adds_u16, a, b => map2 16 addsU a b
  | .subs_u16, a, b => map2 16 subsU a b
  | .max_u16, a, b => map2 16 maxU a b
  | .cmpeq_u16, a, b => map2 16 (fun x y => mask (x == y)) a b
  | .add_i8, a, b => map2 8 (· + ·) a b
  | .sub_i8, a, b => map2 8 (· - ·) a b
  | .max_i8, a, b => map2 8 maxS a b
  | .min_i8, a, b => map2 8 minS a b
  | .cmpgt_i8, a, b => map2 8 (fun x y => mask (decide (y.toInt < x.toInt))) a b
  | .cmpeq_u8, a, b => map2 8 (fun x y => mask (x == y)) a b
  | .add_i32, a, b => map2 32 (· + ·) a b
  | .sub_i32, a, b => map2 32 (· - ·) a b
  | .max_i32, a, b => map2 32 maxS a b
  | .min_i32, a, b => map2 32 minS a b
  | .cmpgt_i32, a, b => map2 32 (fun x y => mask (decide (y.toInt < x.toInt))) a b
  | .cmpeq_i32, a, b => map2 32 (fun x y => mask (x == y)) a b
  | .shuffle_u8, a, b => shuffleU8 a b
  -- 16-bit lane `j`: `sat16 (a[2j] b[2j] + a[2j+1] b[2j+1])`, `a` unsigned and `b` signed bytes (`vpmaddubsw`)
  | .maddubs_u8i8, a, b => ofLanes 16 (fun j =>
      sat16 ((lane 8 a (2 * j)).toNat * (lane 8 b (2 * j)).toInt +
        (lane 8 a (2 * j + 1)).toNat * (lane 8 b (2 * j + 1)).toInt))
  -- 32-bit lane `j`: `a[2j] b[2j] + a[2j+1] b[2j+1]` on signed 16-bit lanes, wrapping (`vpmaddwd`)
  | .madd_i16, a, b => ofLanes 32 (fun j =>
      BitVec.ofInt 32 ((lane 16 a (2 * j)).toInt * (lane 16 b (2 * j)).toInt +
        (lane 16 a (2 * j + 1)).toInt * (lane 16 b (2 * j + 1)).toInt))

inductive VTernOp where
  /-- `blendv_u8 a b m`: byte `j` is `b[j]` if bit 7 of `m[j]` is set, else `a[j]` (`vpblendvb`) -/
  | blendv_u8
  deriving DecidableEq, Repr, Inhabited

def VTernOp.eval : VTernOp → V256 → V256 → V256 → V256
  | .blendv_u8, a, b, m => map3 8 (fun x y c => if c.getLsbD 7 then y else x) a b m

/-- Reductions to a 32-bit scalar. -/
inductive VReduceOp where
  /-- bit `j` = bit 7 of byte `j` (`vpmovmskb`) -/
  | movemask_u8
  | hmax_u8 | hmax_u16
  /-- signed maximum of the 32-bit lanes, as a bit pattern -/
  | hmax_i32
  /-- wrapping sum of the 32-bit lanes -/
  | hsum_i32
  /-- top 32-bit lane (lane 7) -/
  | lane7_u32
  deriving DecidableEq, Repr, Inhabited

/-- Maximum of `g 0, …, g (n-1)` (and `0`). -/
def foldMax (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (foldMax g n) (g n)

/-- Signed maximum of lanes `0 … n` (`n + 1` lanes). -/
def foldMaxS (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | n + 1 => max (foldMaxS g n) (g (n + 1))

def foldSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => foldSum g n + g n

def VReduceOp.eval : VReduceOp → V256 → BitVec 32
  | .movemask_u8, a => BitVec.ofNat 32 (lanesNat 1 (fun j => BitVec.ofBool ((lane 8 a j).getLsbD 7)) 32)
  | .hmax_u8, a => BitVec.ofNat 32 (foldMax (fun j => (lane 8 a j).toNat) 32)
  | .hmax_u16, a => BitVec.ofNat 32 (foldMax (fun j => (lane 16 a j).toNat) 16)
  | .hmax_i32, a => BitVec.ofInt 32 (foldMaxS (fun j => (lane 32 a j).toInt) 7)
  | .hsum_i32, a => BitVec.ofNat 32 (foldSum (fun j => (lane 32 a j).toNat) 8)
  | .lane7_u32, a => lane 32 a 7

/-! ## Memory packing

A vector load from an array of `w`-bit elements reads `256 / w` consecutive
elements, element `idx + j` becoming lane `j`; a store writes them back. -/

/-- Pack `256 / w` element values (natural numbers) into a vector. -/
def pack (w : Nat) (cell : Nat → Nat) : V256 := ofLanes w (fun j => BitVec.ofNat w (cell j))

theorem lanesNat_congr (w : Nat) (f g : Nat → BitVec w) :
    ∀ n, (∀ j < n, f j = g j) → lanesNat w f n = lanesNat w g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [lanesNat, lanesNat_congr w f g n (fun j hj => h j (by omega)), h n (by omega)]

/-- `pack` only depends on the first `256 / w` cells. -/
theorem pack_congr (w : Nat) (f g : Nat → Nat) (h : ∀ j < 256 / w, f j = g j) : pack w f = pack w g := by
  unfold pack ofLanes
  rw [lanesNat_congr w _ _ _ (fun j hj => by rw [h j hj])]

/-! ## Names (shared by the printer, the parser and the C header) -/

def VSplatOp.name : VSplatOp → String
  | .u8 => "lhpc_vsplat_u8" | .u16 => "lhpc_vsplat_u16" | .u32 => "lhpc_vsplat_u32" | .u64 => "lhpc_vsplat_u64"
def VSplatOp.all : List VSplatOp := [.u8, .u16, .u32, .u64]

def VUnOp.name : VUnOp → String
  | .shiftl1_u8 => "lhpc_vshiftl1_u8" | .shiftl1_u16 => "lhpc_vshiftl1_u16"
  | .shiftl1_u32 => "lhpc_vshiftl1_u32" | .rev_u32 => "lhpc_vrev_u32"
def VUnOp.all : List VUnOp := [.shiftl1_u8, .shiftl1_u16, .shiftl1_u32, .rev_u32]

def VBinOp.name : VBinOp → String
  | .and => "lhpc_vand" | .or => "lhpc_vor" | .andnot => "lhpc_vandnot" | .xor => "lhpc_vxor"
  | .adds_u8 => "lhpc_vadds_u8" | .subs_u8 => "lhpc_vsubs_u8" | .max_u8 => "lhpc_vmax_u8"
  | .min_u8 => "lhpc_vmin_u8" | .adds_u16 => "lhpc_vadds_u16" | .subs_u16 => "lhpc_vsubs_u16"
  | .max_u16 => "lhpc_vmax_u16" | .cmpeq_u16 => "lhpc_vcmpeq_u16"
  | .add_i8 => "lhpc_vadd_i8" | .sub_i8 => "lhpc_vsub_i8"
  | .max_i8 => "lhpc_vmax_i8" | .min_i8 => "lhpc_vmin_i8" | .cmpgt_i8 => "lhpc_vcmpgt_i8"
  | .cmpeq_u8 => "lhpc_vcmpeq_u8" | .add_i32 => "lhpc_vadd_i32" | .sub_i32 => "lhpc_vsub_i32"
  | .max_i32 => "lhpc_vmax_i32" | .min_i32 => "lhpc_vmin_i32" | .cmpgt_i32 => "lhpc_vcmpgt_i32"
  | .cmpeq_i32 => "lhpc_vcmpeq_i32" | .shuffle_u8 => "lhpc_vshuffle_u8"
  | .maddubs_u8i8 => "lhpc_vmaddubs_u8i8" | .madd_i16 => "lhpc_vmadd_i16"
def VBinOp.all : List VBinOp :=
  [.and, .or, .andnot, .xor, .adds_u8, .subs_u8, .max_u8, .min_u8, .adds_u16, .subs_u16, .max_u16, .cmpeq_u16,
   .add_i8, .sub_i8, .max_i8, .min_i8, .cmpgt_i8, .cmpeq_u8,
   .add_i32, .sub_i32, .max_i32, .min_i32, .cmpgt_i32, .cmpeq_i32,
   .shuffle_u8, .maddubs_u8i8, .madd_i16]

def VTernOp.name : VTernOp → String
  | .blendv_u8 => "lhpc_vblendv_u8"
def VTernOp.all : List VTernOp := [.blendv_u8]

def VReduceOp.name : VReduceOp → String
  | .movemask_u8 => "lhpc_vmovemask_u8" | .hmax_u8 => "lhpc_vhmax_u8" | .hmax_u16 => "lhpc_vhmax_u16"
  | .hmax_i32 => "lhpc_vhmax_i32" | .hsum_i32 => "lhpc_vhsum_i32" | .lane7_u32 => "lhpc_vlane7_u32"
def VReduceOp.all : List VReduceOp := [.movemask_u8, .hmax_u8, .hmax_u16, .hmax_i32, .hsum_i32, .lane7_u32]

/-- Scalar bit-scan builtins on `uint64_t`. -/
inductive BitOp where
  /-- count trailing zeros; undefined (an error) on 0 -/
  | ctz64
  /-- count leading zeros; undefined (an error) on 0 -/
  | clz64
  | popcnt64
  deriving DecidableEq, Repr, Inhabited


/-- Semantics: `none` for `ctz64 0` and `clz64 0` (undefined behaviour of `__builtin_ctzll`). -/
def BitOp.eval : BitOp → BitVec 64 → Option (BitVec 64)
  | .ctz64, x => if x = 0 then none else some (BitVec.ofNat 64 (lowestBit x.toNat 0 64))
  | .clz64, x => if x = 0 then none else some (BitVec.ofNat 64 (63 - Nat.log2 x.toNat))
  | .popcnt64, x => some (BitVec.ofNat 64 (popNat x.toNat 64))
where
  /-- index of the lowest set bit at or above `i`, searching `fuel` bits -/
  lowestBit (n i : Nat) : Nat → Nat
    | 0 => i
    | fuel + 1 => if n.testBit i then i else lowestBit n (i + 1) fuel
  /-- number of set bits among the low `k` bits -/
  popNat (n : Nat) : Nat → Nat
    | 0 => 0
    | k + 1 => popNat n k + (n.testBit k).toNat

def BitOp.name : BitOp → String
  | .ctz64 => "lhpc_ctz64" | .clz64 => "lhpc_clz64" | .popcnt64 => "lhpc_popcnt64"
def BitOp.all : List BitOp := [.ctz64, .clz64, .popcnt64]

end LeanHPC.Vec
