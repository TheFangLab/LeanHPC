/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# MiniC: abstract syntax of the target C subset

MiniC is a Clight-like subset of ISO C11 (pure expressions, assignments as
statements, structured control flow).  It is deliberately independent of the
Core IR: it has C's own integer types (including the signed `int` that the
integer promotions produce), C's operators, and pointers.

Platform assumption (documented in `docs/TCB.md`): LP64 / x86-64 System V,
`CHAR_BIT = 8`, `int` is 32-bit two's complement, and
`uint8_t = unsigned char`, `uint16_t = unsigned short`,
`uint32_t = unsigned int`, `uint64_t = unsigned long`.

Builtins (`lhpc_*`, implemented in `Emit/leanhpc_intrinsics.h`): the scalar
bit scans `lhpc_ctz64`/`lhpc_clz64`/`lhpc_popcnt64` and the 256-bit vector
operations.  Their semantics is the operator table of `LeanHPC.Vec.Ops`; that
the C header implements this table is a trusted assumption (`docs/TCB.md`).
-/
import LeanHPC.Vec.Ops

namespace LeanHPC.C

open Vec

/-- C integer types used by MiniC. -/
inductive CIntTy where
  /-- `uint8_t` (= `unsigned char`) -/
  | uchar
  /-- `uint16_t` (= `unsigned short`) -/
  | ushort
  /-- `int` (32-bit signed) -/
  | int
  /-- `uint32_t` (= `unsigned int`) -/
  | uint
  /-- `uint64_t` (= `unsigned long`) -/
  | ulong
  deriving DecidableEq, Repr, Inhabited

namespace CIntTy

@[reducible] def width : CIntTy → Nat
  | .uchar => 8 | .ushort => 16 | .int => 32 | .uint => 32 | .ulong => 64

def signed : CIntTy → Bool
  | .int => true
  | _ => false

/-- Integer conversion rank (C11 6.3.1.1). -/
def rank : CIntTy → Nat
  | .uchar => 1 | .ushort => 2 | .int => 3 | .uint => 3 | .ulong => 4

/-- Smallest representable value. -/
def min (t : CIntTy) : Int := if t.signed then -(2 ^ (t.width - 1) : Int) else 0

/-- Largest representable value. -/
def max (t : CIntTy) : Int := if t.signed then (2 ^ (t.width - 1) : Int) - 1 else (2 ^ t.width : Int) - 1

/-- `v` is a value of type `t`. -/
def inRange (t : CIntTy) (v : Int) : Prop := t.min ≤ v ∧ v ≤ t.max

instance (t : CIntTy) (v : Int) : Decidable (t.inRange v) := by
  unfold inRange; infer_instance

/-- The C spelling of the type. -/
def name : CIntTy → String
  | .uchar => "uint8_t" | .ushort => "uint16_t" | .int => "int"
  | .uint => "uint32_t" | .ulong => "uint64_t"

end CIntTy

/-- Types of variables: integers and pointers to integer arrays. -/
inductive CType where
  | int (t : CIntTy)
  /-- `elt *restrict` (or `const elt *restrict` when `isConst`) -/
  | ptr (elt : CIntTy) (isConst : Bool)
  /-- 256-bit vector `simde__m256i` (only for locals) -/
  | m256i
  deriving DecidableEq, Repr, Inhabited

inductive CUnOp where
  /-- unary minus `-e` -/
  | neg
  /-- bitwise complement `~e` -/
  | bnot
  /-- logical negation `!e` -/
  | lnot
  deriving DecidableEq, Repr, Inhabited

inductive CBinOp where
  | add | sub | mul | div | mod
  | band | bor | bxor | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Inhabited

def CBinOp.isCmp : CBinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

def CBinOp.isShift : CBinOp → Bool
  | .shl | .shr => true
  | _ => false

/-- Side-effect-free C expressions. -/
inductive CExpr where
  /-- integer constant of the given type (printed with a type-exact spelling) -/
  | const (t : CIntTy) (v : Int)
  | var (x : String)
  | unop (op : CUnOp) (e : CExpr)
  | binop (op : CBinOp) (a b : CExpr)
  | cast (t : CIntTy) (e : CExpr)
  /-- `a[i]` where `a` is a pointer variable -/
  | index (a : String) (i : CExpr)
  /-- `c ? a : b` -/
  | cond (c a b : CExpr)
  /-- scalar builtin call `lhpc_ctz64(e)` etc. (argument converted to `uint64_t`) -/
  | call1 (op : BitOp) (e : CExpr)
  /-- vector reduction `lhpc_vmovemask_u8(x)` etc. of the vector variable `x`; type `uint32_t` -/
  | vred (op : VReduceOp) (x : String)
  deriving DecidableEq, Repr, Inhabited

/-- Vector expressions (type `simde__m256i`), built from `lhpc_v*` builtin calls. -/
inductive CVExpr where
  | var (x : String)
  /-- `lhpc_vload_<elt>(a, i)`: `256 / width elt` consecutive elements from `a[i]` -/
  | load (elt : CIntTy) (a : String) (i : CExpr)
  | splat (op : VSplatOp) (e : CExpr)
  | un (op : VUnOp) (a : CVExpr)
  | bin (op : VBinOp) (a b : CVExpr)
  | tern (op : VTernOp) (a b c : CVExpr)
  deriving DecidableEq, Repr, Inhabited

/-- C statements. -/
inductive CStmt where
  | skip
  /-- `x = e;` -/
  | assign (x : String) (e : CExpr)
  /-- `a[i] = e;` -/
  | store (a : String) (i e : CExpr)
  | seq (s₁ s₂ : CStmt)
  | ifThenElse (c : CExpr) (s₁ s₂ : CStmt)
  /-- `while (c) s` -/
  | whileLoop (c : CExpr) (s : CStmt)
  /-- `for (x = init; c; x = step) s` -/
  | forLoop (x : String) (init c step : CExpr) (s : CStmt)
  /-- vector variable assignment `x = e;` -/
  | vassign (x : String) (e : CVExpr)
  /-- `lhpc_vstore_<elt>(a, i, e);` -/
  | vstore (elt : CIntTy) (a : String) (i : CExpr) (e : CVExpr)
  /-- `while (c) { if (!b) break; s }` -/
  | whileBrk (c b : CExpr) (s : CStmt)
  /-- `for (x = init; c; x = step) { if (!b) break; s }` -/
  | forBrk (x : String) (init c step b : CExpr) (s : CStmt)
  deriving DecidableEq, Repr, Inhabited

/-- A C function definition with block-scope locals declared at the top and a
single `return` at the end. -/
structure CFunc where
  name : String
  params : List (String × CType)
  locals : List (String × CIntTy)
  body : CStmt
  ret : CExpr
  retTy : CIntTy
  /-- vector locals (`simde__m256i`) -/
  vlocals : List String := []
  deriving DecidableEq, Repr, Inhabited

end LeanHPC.C
