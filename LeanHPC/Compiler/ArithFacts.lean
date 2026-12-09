/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

Arithmetic facts used by the compiler correctness proof.
-/
import LeanHPC.C.Semantics

namespace LeanHPC.Compiler

open C

@[simp] theorem tdiv_natCast (a b : Nat) : Int.tdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := rfl
@[simp] theorem tmod_natCast (a b : Nat) : Int.tmod (a : Int) (b : Int) = ((a % b : Nat) : Int) := rfl

theorem toBits_natCast {w a : Nat} (h : a < 2 ^ w) : toBits w (a : Int) = a := by
  unfold toBits
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  simp

@[simp] theorem ofBits_uint (n : Nat) : ofBits .uint n = n := by simp [ofBits, CIntTy.signed]
@[simp] theorem ofBits_ulong (n : Nat) : ofBits .ulong n = n := by simp [ofBits, CIntTy.signed]
@[simp] theorem ofBits_uchar (n : Nat) : ofBits .uchar n = n := by simp [ofBits, CIntTy.signed]

theorem and_toNat_lt {w : Nat} (x y : BitVec w) : x.toNat &&& y.toNat < 2 ^ w := by
  simpa using (x &&& y).isLt
theorem or_toNat_lt {w : Nat} (x y : BitVec w) : x.toNat ||| y.toNat < 2 ^ w := by
  simpa using (x ||| y).isLt
theorem xor_toNat_lt {w : Nat} (x y : BitVec w) : x.toNat ^^^ y.toNat < 2 ^ w := by
  simpa using (x ^^^ y).isLt
theorem div_toNat_le {w : Nat} (x y : BitVec w) : x.toNat / y.toNat ≤ x.toNat := Nat.div_le_self _ _
theorem mod_toNat_le {w : Nat} (x y : BitVec w) (h : y.toNat ≠ 0) : x.toNat % y.toNat < y.toNat :=
  Nat.mod_lt _ (by omega)

theorem toNat_ne_zero_of_ne {w : Nat} {y : BitVec w} (h : ¬ y = 0#w) : y.toNat ≠ 0 := by
  intro h'; apply h; exact BitVec.eq_of_toNat_eq (by simpa using h')

theorem beq_toNat_int {w : Nat} (x y : BitVec w) :
    (((x == y).toNat : Nat) : Int) = if (x.toNat : Int) = (y.toNat : Int) then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
    have hb : (x == y) = false := beq_eq_false_iff_ne.mpr h
    rw [hb, ite_eq_right (by omega)]; rfl

theorem bne_toNat_int {w : Nat} (x y : BitVec w) :
    (((x != y).toNat : Nat) : Int) = if (x.toNat : Int) = (y.toNat : Int) then 0 else 1 := by
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
    have hb : (x != y) = true := bne_iff_ne.mpr h
    rw [hb, ite_eq_right (by omega)]; rfl

end LeanHPC.Compiler
