/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Compositional evaluation of `u64` expressions as natural numbers

Lemmas of the form "if the operands evaluate to `ofNat x` and `ofNat y` then
the expression evaluates to `ofNat (x ⊕ y)`", with the side conditions that
rule out wrap-around.  Kernel proofs chain them to evaluate index and bound
arithmetic without unfolding `BitVec` operations.
-/
import LeanHPC.IR.Logic

namespace LeanHPC.IR.NatEval

open IR

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

theorem ev_lit (st : State) (x : Nat) : eval st (.lit (N64 x)) = some (N64 x) := rfl

theorem ev_add {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (N64 x))
    (h₂ : eval st e₂ = some (N64 y)) : eval st (.bin .add e₁ e₂) = some (N64 (x + y)) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, arithBV, ofNat64_add]

theorem ev_sub {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (N64 x))
    (h₂ : eval st e₂ = some (N64 y)) (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    eval st (.bin .sub e₁ e₂) = some (N64 (x - y)) := by
  simp only [eval_bin, h₁, h₂, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true,
    ite_false, Option.map_some]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega)]; omega

theorem ev_mul {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (N64 x))
    (h₂ : eval st e₂ = some (N64 y)) : eval st (.bin .mul e₁ e₂) = some (N64 (x * y)) := by
  simp only [eval_bin, h₁, h₂, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true,
    ite_false, Option.map_some]
  congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem ev_shr {st : State} {e₁ : Expr} {x s : Nat} (h₁ : eval st e₁ = some (N64 x)) (hs : s < 64)
    (hx : x < 2 ^ 64) : eval st (.bin .shr e₁ (.lit (N64 s))) = some (N64 (x / 2 ^ s)) := by
  simp only [eval_bin, h₁, eval_lit, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true,
    ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), hs, ite_true, Option.map_some]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x / 2 ^ s < 2 ^ 64 by exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem ev_shl {st : State} {e₁ : Expr} {x s : Nat} (h₁ : eval st e₁ = some (N64 x)) (hs : s < 64) :
    eval st (.bin .shl e₁ (.lit (N64 s))) = some (N64 (x * 2 ^ s)) := by
  simp only [eval_bin, h₁, eval_lit, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true,
    ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), hs, ite_true, Option.map_some]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]

theorem ev_lt {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (N64 x))
    (h₂ : eval st e₂ = some (N64 y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    eval st (.bin .lt e₁ e₂) = some (.bool (decide (x < y))) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, cmpBV, BitVec.ult, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ev_le {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (N64 x))
    (h₂ : eval st e₂ = some (N64 y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    eval st (.bin .le e₁ e₂) = some (.bool (decide (x ≤ y))) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, cmpBV, BitVec.ule, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ev_eq {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (N64 x))
    (h₂ : eval st e₂ = some (N64 y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    eval st (.bin .eq e₁ e₂) = some (.bool (decide (x = y))) := by
  simp only [eval_bin, h₁, h₂, Option.bind_some, evalBin, binBV, BinOp.isCmp, cmpBV, ite_true, Option.map_some]
  congr 2
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this

theorem ev_sel {st : State} {c e₁ e₂ : Expr} {cv : Bool} {x y : Nat} (hc : eval st c = some (.bool cv))
    (h₁ : eval st e₁ = some (N64 x)) (h₂ : eval st e₂ = some (N64 y)) :
    eval st (.select c e₁ e₂) = some (N64 (if cv then x else y)) := by
  rw [eval_select_eq, hc]; cases cv <;> simp [h₁, h₂]

end LeanHPC.IR.NatEval
