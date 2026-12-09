/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Core IR: types, values and abstract syntax

The Core IR is the deeply embedded low-level language of Lean-HPC.  It is a
small, first-order, structured imperative language designed so that

* every construct has a direct, idiomatic C counterpart (no runtime, no boxing,
  no hidden allocation);
* its semantics (`LeanHPC.IR.Semantics`) is a *total* structurally recursive
  function, which makes symbolic execution by `simp` practical;
* every source of C undefined behaviour (out-of-bounds access, uninitialised
  read, division by zero, over-wide shifts) is an explicit *error* of the IR
  semantics, so proving that an IR program does not fail rules it out.

Integers are fixed-width and **unsigned** (wrap-around arithmetic, exactly the
semantics of C unsigned types).  Arrays are only passed in as function
parameters; each parameter denotes a separate memory block.  This matches the
C `restrict` contract emitted by the code generator.
-/

import LeanHPC.Vec.Ops

namespace LeanHPC.IR

open Vec

/-- Fixed-width unsigned machine integer types. -/
inductive IntTy where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr, Inhabited

/-- Bit width of an integer type. -/
@[reducible] def IntTy.width : IntTy → Nat
  | .u8 => 8
  | .u16 => 16
  | .u32 => 32
  | .u64 => 64

theorem IntTy.width_pos (t : IntTy) : 0 < t.width := by cases t <;> decide

/-- Scalar types of the IR. -/
inductive Ty where
  | int (t : IntTy)
  | bool
  /-- 256-bit vector (only held in vector locals, see `Func.vlocals`) -/
  | v256
  deriving DecidableEq, Repr, Inhabited

/-- Runtime values.  One constructor per type keeps pattern matching on values
non-dependent, which keeps proofs simple. -/
inductive Val where
  | u8 (x : BitVec 8)
  | u16 (x : BitVec 16)
  | u32 (x : BitVec 32)
  | u64 (x : BitVec 64)
  | bool (b : Bool)
  | v256 (x : BitVec 256)
  deriving DecidableEq, Repr, Inhabited

namespace Val

/-- The type of a value. -/
def ty : Val → Ty
  | .u8 _ => .int .u8
  | .u16 _ => .int .u16
  | .u32 _ => .int .u32
  | .u64 _ => .int .u64
  | .bool _ => .bool
  | .v256 _ => .v256

/-- Build an integer value of type `t` from a natural number (taken modulo `2^w`). -/
def ofNat : IntTy → Nat → Val
  | .u8, n => .u8 (BitVec.ofNat 8 n)
  | .u16, n => .u16 (BitVec.ofNat 16 n)
  | .u32, n => .u32 (BitVec.ofNat 32 n)
  | .u64, n => .u64 (BitVec.ofNat 64 n)

/-- The natural-number denotation of a scalar (booleans are `0`/`1`). -/
def toNat : Val → Nat
  | .u8 x => x.toNat
  | .u16 x => x.toNat
  | .u32 x => x.toNat
  | .u64 x => x.toNat
  | .bool b => b.toNat
  | .v256 x => x.toNat

@[simp] theorem toNat_bool (b : Bool) : (Val.bool b).toNat = b.toNat := rfl
@[simp] theorem toNat_u8 (x : BitVec 8) : (Val.u8 x).toNat = x.toNat := rfl
@[simp] theorem toNat_u16 (x : BitVec 16) : (Val.u16 x).toNat = x.toNat := rfl
@[simp] theorem toNat_u32 (x : BitVec 32) : (Val.u32 x).toNat = x.toNat := rfl
@[simp] theorem toNat_u64 (x : BitVec 64) : (Val.u64 x).toNat = x.toNat := rfl

@[simp] theorem ty_ofNat (t : IntTy) (n : Nat) : (ofNat t n).ty = .int t := by
  cases t <;> rfl

theorem toNat_ofNat (t : IntTy) (n : Nat) : (ofNat t n).toNat = n % 2 ^ t.width := by
  cases t <;> simp [ofNat, toNat, IntTy.width]

theorem toNat_lt (v : Val) (t : IntTy) (h : v.ty = .int t) : v.toNat < 2 ^ t.width := by
  cases v <;> cases t <;> simp_all [ty, toNat, BitVec.isLt]

end Val

/-- Unary operators. -/
inductive UnOp where
  /-- bitwise complement `~x` -/
  | bnot
  /-- wrapping negation `-x` (i.e. `2^w - x`) -/
  | neg
  /-- boolean negation `!b` -/
  | lnot
  /-- bit scan / population count on `u64` (`ctz64`/`clz64` of 0 is an error) -/
  | bitop (op : BitOp)
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators.  Arithmetic is modular; comparisons are unsigned. -/
inductive BinOp where
  | add | sub | mul
  /-- unsigned division; division by zero is an error -/
  | div
  /-- unsigned remainder; remainder by zero is an error -/
  | mod
  | band | bor | bxor
  /-- left shift; a shift amount `≥ width` is an error -/
  | shl
  /-- logical right shift; a shift amount `≥ width` is an error -/
  | shr
  | eq | ne | lt | le
  deriving DecidableEq, Repr, Inhabited

/-- Comparison operators produce a `bool`. -/
def BinOp.isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le => true
  | _ => false

/-- Pure expressions. -/
inductive Expr where
  | var (x : String)
  | lit (v : Val)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (a b : Expr)
  /-- integer conversion (truncation / zero extension); `bool → int` gives `0/1` -/
  | cast (t : IntTy) (e : Expr)
  /-- array read `arr[idx]`; `idx : u64` -/
  | load (arr : String) (idx : Expr)
  /-- `c ? a : b` (both arms must be defined) -/
  | select (c a b : Expr)
  /-- reduction of the vector local `x` to a `u32` -/
  | vred (op : VReduceOp) (x : String)
  deriving DecidableEq, Repr, Inhabited

/-- Vector expressions (value type `v256`).  Scalar sub-expressions are `Expr`s;
an `Expr` refers to a vector only through a vector local (`Expr.vred`), so the
two syntactic categories are not mutually recursive. -/
inductive VExpr where
  | var (x : String)
  /-- `256 / w` consecutive elements `arr[idx] …` of a `w`-bit array; lane `j` is `arr[idx + j]` -/
  | load (arr : String) (idx : Expr)
  | splat (op : VSplatOp) (e : Expr)
  | un (op : VUnOp) (a : VExpr)
  | bin (op : VBinOp) (a b : VExpr)
  | tern (op : VTernOp) (a b c : VExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Statements. -/
inductive Stmt where
  | skip
  | assign (x : String) (e : Expr)
  /-- array write `arr[idx] := val` -/
  | store (arr : String) (idx val : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (s₁ s₂ : Stmt)
  /-- counted loop `for (i = lo; i < hi; i++) body`; `hi` is evaluated once -/
  | loop (i : String) (lo hi : Expr) (body : Stmt)
  /-- vector local assignment `x := e` -/
  | vassign (x : String) (e : VExpr)
  /-- vector store: lane `j` of `e` to `arr[idx + j]` -/
  | vstore (arr : String) (idx : Expr) (e : VExpr)
  /-- counted loop with early exit: before each iteration (counter `k`),
  `cond` is evaluated with `i = k`; `false` ends the loop (with `i = k`) -/
  | loopCond (i : String) (lo hi : Expr) (cond : Expr) (body : Stmt)
  deriving DecidableEq, Repr, Inhabited

/-- Kinds of function parameters. -/
inductive ParamKind where
  | scalar (t : Ty)
  /-- pointer to a separate buffer of `elt`; `mutable = false` means read-only -/
  | array (elt : IntTy) (mutable : Bool)
  /-- a vector local (`v256`); never a parameter -/
  | vec
  deriving DecidableEq, Repr, Inhabited

/-- A function: parameters, local scalar variables, body and a returned expression. -/
structure Func where
  name : String
  params : List (String × ParamKind)
  locals : List (String × Ty)
  body : Stmt
  ret : Expr
  retTy : Ty
  /-- vector locals (type `v256`) -/
  vlocals : List String := []
  deriving Repr, Inhabited

/-- Sequential composition of a list of statements. -/
def Stmt.block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.block ss)

end LeanHPC.IR

namespace LeanHPC.IR
@[simp] theorem Stmt.block_nil : Stmt.block [] = .skip := rfl
@[simp] theorem Stmt.block_one (s : Stmt) : Stmt.block [s] = s := rfl
@[simp] theorem Stmt.block_cons₂ (s t : Stmt) (ss : List Stmt) :
    Stmt.block (s :: t :: ss) = .seq s (Stmt.block (t :: ss)) := rfl
end LeanHPC.IR
