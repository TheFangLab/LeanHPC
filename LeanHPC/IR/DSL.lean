/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Embedded surface syntax for the Core IR

Kernels are ordinary Lean values of type `Func`, written with the combinators
and notations below.  Because they are built by Lean functions, any Lean
computation can be used at *generation time* (staging): loop unrolling,
specialisation on compile-time constants, etc. — the generated IR is then
checked, verified and compiled like any other IR.

```
open LeanHPC.IR.DSL in
def sum : Func := fn "lhpc_sum" [arr "x" .u64, scalar "n" (.int .u64)] [("s", .int .u64), ("i", .int .u64)]
  (block [
    "s" ::= 0,
    for_ "i" 0 (v "n") ("s" ::= v "s" + ld "x" (v "i"))
  ]) (v "s") (.int .u64)
```
-/
import LeanHPC.IR.Syntax

namespace LeanHPC.IR.DSL

/-- Variable reference. -/
def v (x : String) : Expr := .var x

/-- Numeric literals denote `u64` constants. -/
instance (n : Nat) : OfNat Expr n := ⟨.lit (.u64 (BitVec.ofNat 64 n))⟩

def u8 (n : Nat) : Expr := .lit (.u8 (BitVec.ofNat 8 n))
def u16 (n : Nat) : Expr := .lit (.u16 (BitVec.ofNat 16 n))
def u32 (n : Nat) : Expr := .lit (.u32 (BitVec.ofNat 32 n))
def u64 (n : Nat) : Expr := .lit (.u64 (BitVec.ofNat 64 n))
def tt : Expr := .lit (.bool true)
def ff : Expr := .lit (.bool false)

instance : Add Expr := ⟨.bin .add⟩
instance : Sub Expr := ⟨.bin .sub⟩
instance : Mul Expr := ⟨.bin .mul⟩
instance : Div Expr := ⟨.bin .div⟩
instance : Mod Expr := ⟨.bin .mod⟩
instance : AndOp Expr := ⟨.bin .band⟩
instance : OrOp Expr := ⟨.bin .bor⟩
instance : XorOp Expr := ⟨.bin .bxor⟩
instance : ShiftLeft Expr := ⟨.bin .shl⟩
instance : ShiftRight Expr := ⟨.bin .shr⟩
instance : Complement Expr := ⟨.un .bnot⟩
instance : Neg Expr := ⟨.un .neg⟩

def eq (a b : Expr) : Expr := .bin .eq a b
def ne (a b : Expr) : Expr := .bin .ne a b
def lt (a b : Expr) : Expr := .bin .lt a b
def le (a b : Expr) : Expr := .bin .le a b
def not (a : Expr) : Expr := .un .lnot a

infix:50 " <ᵤ " => lt
infix:50 " ≤ᵤ " => le
infix:50 " =ᵤ " => eq
infix:50 " ≠ᵤ " => ne

/-- Array read `a[i]`. -/
def ld (a : String) (i : Expr) : Expr := .load a i
/-- Conversion to an integer type. -/
def cast (t : IntTy) (e : Expr) : Expr := .cast t e
/-- `c ? a : b` -/
def sel (c a b : Expr) : Expr := .select c a b

/-- Assignment `x := e`. -/
infix:40 " ::= " => Stmt.assign
/-- Array write `a[i] := e`. -/
def st (a : String) (i e : Expr) : Stmt := .store a i e
/-- Counted loop `for (i = lo; i < hi; i++) body`. -/
def for_ (i : String) (lo hi : Expr) (body : Stmt) : Stmt := .loop i lo hi body
def if_ (c : Expr) (s₁ s₂ : Stmt) : Stmt := .ite c s₁ s₂
def when (c : Expr) (s : Stmt) : Stmt := .ite c s .skip
def block (ss : List Stmt) : Stmt := Stmt.block ss

/-- Parameter declarations. -/
def scalar (x : String) (t : Ty) : String × ParamKind := (x, .scalar t)
def arr (x : String) (elt : IntTy) : String × ParamKind := (x, .array elt false)
def arrMut (x : String) (elt : IntTy) : String × ParamKind := (x, .array elt true)

/-! Unfolding lemmas (used by symbolic execution in kernel proofs). -/
@[simp] theorem v_def (x : String) : v x = .var x := rfl
@[simp] theorem ofNat_def (n : Nat) : (OfNat.ofNat n : Expr) = .lit (.u64 (BitVec.ofNat 64 n)) := rfl
@[simp] theorem u8_def (n : Nat) : u8 n = .lit (.u8 (BitVec.ofNat 8 n)) := rfl
@[simp] theorem u16_def (n : Nat) : u16 n = .lit (.u16 (BitVec.ofNat 16 n)) := rfl
@[simp] theorem u32_def (n : Nat) : u32 n = .lit (.u32 (BitVec.ofNat 32 n)) := rfl
@[simp] theorem u64_def (n : Nat) : u64 n = .lit (.u64 (BitVec.ofNat 64 n)) := rfl
@[simp] theorem add_def (a b : Expr) : a + b = .bin .add a b := rfl
@[simp] theorem sub_def (a b : Expr) : a - b = .bin .sub a b := rfl
@[simp] theorem mul_def (a b : Expr) : a * b = .bin .mul a b := rfl
@[simp] theorem div_def (a b : Expr) : a / b = .bin .div a b := rfl
@[simp] theorem mod_def (a b : Expr) : a % b = .bin .mod a b := rfl
@[simp] theorem and_def (a b : Expr) : a &&& b = .bin .band a b := rfl
@[simp] theorem or_def (a b : Expr) : a ||| b = .bin .bor a b := rfl
@[simp] theorem xor_def (a b : Expr) : a ^^^ b = .bin .bxor a b := rfl
@[simp] theorem shl_def (a b : Expr) : a <<< b = .bin .shl a b := rfl
@[simp] theorem shr_def (a b : Expr) : a >>> b = .bin .shr a b := rfl
@[simp] theorem compl_def (a : Expr) : ~~~a = .un .bnot a := rfl
@[simp] theorem neg_def (a : Expr) : -a = .un .neg a := rfl
@[simp] theorem eq_def' (a b : Expr) : eq a b = .bin .eq a b := rfl
@[simp] theorem ne_def' (a b : Expr) : ne a b = .bin .ne a b := rfl
@[simp] theorem lt_def' (a b : Expr) : lt a b = .bin .lt a b := rfl
@[simp] theorem le_def' (a b : Expr) : le a b = .bin .le a b := rfl
@[simp] theorem not_def' (a : Expr) : not a = .un .lnot a := rfl
@[simp] theorem ld_def (a : String) (i : Expr) : ld a i = .load a i := rfl
@[simp] theorem cast_def (t : IntTy) (e : Expr) : cast t e = .cast t e := rfl
@[simp] theorem sel_def (c a b : Expr) : sel c a b = .select c a b := rfl
@[simp] theorem st_def (a : String) (i e : Expr) : st a i e = .store a i e := rfl
@[simp] theorem for_def (i : String) (lo hi : Expr) (s : Stmt) : for_ i lo hi s = .loop i lo hi s := rfl
@[simp] theorem if_def (c : Expr) (s₁ s₂ : Stmt) : if_ c s₁ s₂ = .ite c s₁ s₂ := rfl
@[simp] theorem when_def (c : Expr) (s : Stmt) : when c s = .ite c s .skip := rfl
@[simp] theorem block_def (ss : List Stmt) : block ss = Stmt.block ss := rfl

/-- Function definition. -/
def fn (name : String) (params : List (String × ParamKind)) (locals : List (String × Ty))
    (body : Stmt) (ret : Expr) (retTy : Ty) : Func :=
  { name, params, locals, body, ret, retTy }

/-! ## Builtins, vectors and early-exit loops (v2) -/

open Vec in
/-- A function with vector locals. -/
def fnv (name : String) (params : List (String × ParamKind)) (locals : List (String × Ty))
    (vlocals : List String) (body : Stmt) (ret : Expr) (retTy : Ty) : Func :=
  { name, params, locals, body, ret, retTy, vlocals }

def ctz64 (e : Expr) : Expr := .un (.bitop .ctz64) e
def clz64 (e : Expr) : Expr := .un (.bitop .clz64) e
def popcnt64 (e : Expr) : Expr := .un (.bitop .popcnt64) e

/-- Vector variable. -/
def vv (x : String) : VExpr := .var x
/-- Vector load of `256 / w` elements of `a` from index `i`. -/
def vld (a : String) (i : Expr) : VExpr := .load a i
def vsplat (op : Vec.VSplatOp) (e : Expr) : VExpr := .splat op e
def vun (op : Vec.VUnOp) (a : VExpr) : VExpr := .un op a
def vbin (op : Vec.VBinOp) (a b : VExpr) : VExpr := .bin op a b
def vtern (op : Vec.VTernOp) (a b c : VExpr) : VExpr := .tern op a b c
/-- Reduction of a vector variable to a `u32`. -/
def vred (op : Vec.VReduceOp) (x : String) : Expr := .vred op x
/-- Vector variable assignment. -/
def vset (x : String) (e : VExpr) : Stmt := .vassign x e
/-- Vector store. -/
def vst (a : String) (i : Expr) (e : VExpr) : Stmt := .vstore a i e
/-- `for i in lo..hi while c do body` (exits with `i` = the first index where `c` is false). -/
def forWhile (i : String) (lo hi c : Expr) (body : Stmt) : Stmt := .loopCond i lo hi c body

end LeanHPC.IR.DSL
