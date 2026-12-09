/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Operator-level simulation lemmas for the IR → MiniC compiler

Each lemma states that, if the C operands evaluate to the C images of the IR
operands, then the compiled operator evaluates (under the MiniC semantics, with
its integer promotions, usual arithmetic conversions and undefined-behaviour
checks) to the C image of the IR result.  These cover every
`(type, operator)` combination of the IR.
-/
import LeanHPC.Compiler.Lower
import LeanHPC.Compiler.ArithFacts

set_option linter.unusedSimpArgs false

namespace LeanHPC.Compiler

open IR C

theorem arith_sim {Γ : CTyEnv} {cst : CState} {ca cb : CExpr} (t : IntTy) (op : BinOp)
    (va vb v : Val) (hta : va.ty = .int t) (htb : vb.ty = .int t) (hcmp : op.isCmp = false)
    (hev : evalBin op va vb = some v)
    (ha : ceval Γ cst ca = some (cty t, (va.toNat : Int))) (hb : ceval Γ cst cb = some (cty t, (vb.toNat : Int))) :
    v.ty = .int t ∧ ceval Γ cst (compileArith t (cbinop op) ca cb) = some (cty t, (v.toNat : Int)) := by
  rcases va with x | x | x | x | x <;> rcases vb with y | y | y | y | y <;> simp [Val.ty] at hta <;>
    subst hta <;> simp [Val.ty] at htb
  all_goals
    have hx := x.isLt; have hy := y.isLt
    have h1 := and_toNat_lt x y; have h2 := or_toNat_lt x y; have h3 := xor_toNat_lt x y
    have h4 := div_toNat_le x y
    cases op <;> simp [BinOp.isCmp] at hcmp <;>
      simp [evalBin, binBV, BinOp.isCmp, arithBV] at hev
  all_goals
    first
    | obtain ⟨z, ⟨hy0, rfl⟩, rfl⟩ := hev; have hy0' := toNat_ne_zero_of_ne hy0
    | obtain ⟨hy0, rfl⟩ := hev
    | subst hev
  all_goals
    simp [Val.ty, Val.toNat, compileArith, IntTy.wide, cty, cbinop, ceval, ha, hb, CBinOp.isShift,
      CBinOp.isCmp, CIntTy.promote, CIntTy.usualArith, CIntTy.rank, CIntTy.signed, convert,
      arithOp, wrapOrUB, shiftOp, CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max]
  all_goals try simp (disch := omega) only [Int.emod_eq_of_lt, toBits_natCast]
  all_goals try rw [ite_eq_right (by omega)]
  all_goals try simp [*, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  all_goals try simp (disch := omega) only [Int.emod_eq_of_lt, toBits_natCast]
  all_goals try simp only [Int.shiftLeft_eq, Int.shiftRight_eq_div_pow, Int.natCast_pow, Int.cast_ofNat_Int]
  all_goals first
    | rfl
    | omega
    | (have q1 := Int.ediv_nonneg (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)
       have q2 := Int.ediv_le_self (↑y.toNat : Int) (Int.natCast_nonneg x.toNat)
       generalize (↑x.toNat : Int) / ↑y.toNat = q at *; omega)
    | (have q1 := Int.emod_nonneg (↑x.toNat : Int) (b := ↑y.toNat) (by omega)
       have q2 := Int.emod_lt_of_pos (↑x.toNat : Int) (b := ↑y.toNat) (by omega)
       generalize (↑x.toNat : Int) % ↑y.toNat = q at *; omega)
    | (have q0 : (0:Int) ≤ 2 ^ y.toNat := Int.pow_nonneg (by decide)
       have q1 := Int.ediv_nonneg (Int.natCast_nonneg x.toNat) q0
       have q2 := Int.ediv_le_self ((2:Int) ^ y.toNat) (Int.natCast_nonneg x.toNat)
       generalize (↑x.toNat : Int) / 2 ^ y.toNat = q at *; omega)


theorem cmp_sim {Γ : CTyEnv} {cst : CState} {ca cb : CExpr} (t : IntTy) (op : BinOp)
    (va vb v : Val) (hta : va.ty = .int t) (htb : vb.ty = .int t) (hcmp : op.isCmp = true)
    (hev : evalBin op va vb = some v)
    (ha : ceval Γ cst ca = some (cty t, (va.toNat : Int))) (hb : ceval Γ cst cb = some (cty t, (vb.toNat : Int))) :
    v.ty = .bool ∧ ceval Γ cst (.cast .uchar (.binop (cbinop op) ca cb)) = some (.uchar, (v.toNat : Int)) := by
  rcases va with x | x | x | x | x <;> rcases vb with y | y | y | y | y <;> simp [Val.ty] at hta <;>
    subst hta <;> simp [Val.ty] at htb
  all_goals
    have hx := x.isLt; have hy := y.isLt
    cases op <;> simp [BinOp.isCmp] at hcmp <;>
      simp [evalBin, binBV, BinOp.isCmp, cmpBV] at hev <;> subst hev
  all_goals
    simp [Val.ty, Val.toNat, cty, cbinop, ceval, ha, hb, CBinOp.isShift,
      CBinOp.isCmp, CIntTy.promote, CIntTy.usualArith, CIntTy.rank, CIntTy.signed, convert, cmpOp,
      CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max, BitVec.ult, BitVec.ule, BitVec.toNat_eq]
  all_goals try rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  all_goals try simp only [beq_toNat_int, bne_toNat_int]
  all_goals try simp (disch := omega) only [Int.emod_eq_of_lt]
  all_goals try simp only [Option.bind_some]
  all_goals first
    | ((split <;> simp) <;> done)
    | ((by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega) <;> done)
    | ((by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega) <;> done)


theorem bool_sim {Γ : CTyEnv} {cst : CState} {ca cb : CExpr} (op : BinOp)
    (va vb v : Val) (hta : va.ty = .bool) (htb : vb.ty = .bool)
    (hev : evalBin op va vb = some v)
    (ha : ceval Γ cst ca = some (.uchar, (va.toNat : Int))) (hb : ceval Γ cst cb = some (.uchar, (vb.toNat : Int))) :
    v.ty = .bool ∧ ceval Γ cst (.cast .uchar (.binop (cbinop op) ca cb)) = some (.uchar, (v.toNat : Int)) := by
  rcases va with x | x | x | x | x <;> simp [Val.ty] at hta
  rcases vb with y | y | y | y | y <;> simp [Val.ty] at htb
  cases op <;> simp [evalBin, binBool] at hev <;> subst hev <;>
    cases x <;> cases y <;>
    simp [Val.ty, Val.toNat, cty, cbinop, ceval, ha, hb, CBinOp.isShift,
      CBinOp.isCmp, CIntTy.promote, CIntTy.usualArith, CIntTy.rank, CIntTy.signed, convert, cmpOp, arithOp,
      CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max, toBits, ofBits] <;> decide

theorem un_sim {Γ : CTyEnv} {cst : CState} {ce : CExpr} (t : IntTy) (op : UnOp) (cop : CUnOp)
    (hop : (op = .bnot ∧ cop = .bnot) ∨ (op = .neg ∧ cop = .neg))
    (va v : Val) (hta : va.ty = .int t) (hev : evalUn op va = some v)
    (ha : ceval Γ cst ce = some (cty t, (va.toNat : Int))) :
    v.ty = .int t ∧ ceval Γ cst (compileUnInt t cop ce) = some (cty t, (v.toNat : Int)) := by
  rcases va with x | x | x | x | x <;> simp [Val.ty] at hta <;> subst hta <;>
    have hx := x.isLt <;>
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [evalUn] at hev <;> subst hev <;>
    simp [Val.ty, Val.toNat, compileUnInt, IntTy.wide, cty, ceval, ha, CIntTy.promote, CIntTy.rank,
      CIntTy.signed, convert, wrapOrUB, CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max,
      BitVec.toNat_not, BitVec.toNat_neg] <;>
    (try simp (disch := omega) only [Int.emod_eq_of_lt, toBits_natCast]) <;>
    omega

end LeanHPC.Compiler
