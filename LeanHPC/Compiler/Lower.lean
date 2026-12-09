/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Lowering: Core IR → MiniC

Type mapping: `u8 ↦ uint8_t`, `u16 ↦ uint16_t`, `u32 ↦ uint32_t`,
`u64 ↦ uint64_t`, `bool ↦ uint8_t` holding `0/1`.

Invariant (proved in `Compiler.Correct`): the compiled form of an IR expression
of type `t` has C type exactly `tyC t`.  To achieve this while respecting the
C integer promotions:

* `u32`/`u64` arithmetic is emitted directly (no promotion happens);
* `u8`/`u16` operands are first converted to `uint32_t`, so that the promotion
  to (signed) `int` can never overflow (e.g. `uint16_t * uint16_t`, which is UB
  in C when performed in `int`), and the result is converted back;
* comparisons and boolean operators yield `int` and are converted to `uint8_t`.
-/
import LeanHPC.IR.Typing
import LeanHPC.C.Semantics

namespace LeanHPC.Compiler

open IR C

/-- C type of an IR integer type. -/
def cty : IntTy → CIntTy
  | .u8 => .uchar | .u16 => .ushort | .u32 => .uint | .u64 => .ulong

/-- C type of an IR scalar type. -/
def tyC : Ty → CIntTy
  | .int t => cty t
  | .bool => .uchar
  -- unused: vector values never occur in scalar positions
  | .v256 => .ulong

/-- Types not affected by the integer promotions. -/
def _root_.LeanHPC.IR.IntTy.wide : IntTy → Bool
  | .u32 | .u64 => true
  | _ => false

/-- C type of a parameter kind. -/
def kindC : ParamKind → CType
  | .scalar t => .int (tyC t)
  | .array elt m => .ptr (cty elt) (!m)
  | .vec => .m256i

/-- The C typing environment induced by an IR typing environment. -/
def cTyEnv (Γ : TyEnv) : CTyEnv := fun x => (Γ x).map kindC

def cbinop : BinOp → CBinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .band => .band | .bor => .bor | .bxor => .bxor | .shl => .shl | .shr => .shr
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le

/-- Compile an arithmetic/bitwise/shift operation at integer type `t`. -/
def compileArith (t : IntTy) (op : CBinOp) (ca cb : CExpr) : CExpr :=
  if t.wide then .binop op ca cb
  else .cast (cty t) (.binop op (.cast .uint ca) (.cast .uint cb))

/-- Compile a unary integer operation at type `t`. -/
def compileUnInt (t : IntTy) (op : CUnOp) (ce : CExpr) : CExpr :=
  if t.wide then .unop op ce else .cast (cty t) (.unop op (.cast .uint ce))

/-- Expression compilation (fails on ill-typed input). -/
def compileExpr (Γ : TyEnv) : Expr → Option CExpr
  | .var x => some (.var x)
  | .lit v => some (.const (tyC v.ty) v.toNat)
  | .un op e => do
      let ce ← compileExpr Γ e
      match op, typeOf Γ e with
      | .bnot, some (.int t) => some (compileUnInt t .bnot ce)
      | .neg, some (.int t) => some (compileUnInt t .neg ce)
      | .lnot, some .bool => some (.cast .uchar (.unop .lnot ce))
      | .bitop b, some (.int .u64) => some (.call1 b ce)
      | _, _ => none
  | .bin op a b => do
      let ca ← compileExpr Γ a
      let cb ← compileExpr Γ b
      match typeOf Γ a with
      | some (.int t) =>
          if op.isCmp then some (.cast .uchar (.binop (cbinop op) ca cb))
          else some (compileArith t (cbinop op) ca cb)
      | some .bool => some (.cast .uchar (.binop (cbinop op) ca cb))
      | _ => none
  | .cast t e => do
      let ce ← compileExpr Γ e
      match typeOf Γ e with
      | some s => if s = .int t then some ce else some (.cast (cty t) ce)
      | none => none
  | .load a i => do
      let ci ← compileExpr Γ i
      some (.index a ci)
  | .select c a b => do
      let cc ← compileExpr Γ c
      let ca ← compileExpr Γ a
      let cb ← compileExpr Γ b
      match typeOf Γ a with
      | some (.int t) => if t.wide then some (.cond cc ca cb) else some (.cast (cty t) (.cond cc ca cb))
      | some .bool => some (.cast .uchar (.cond cc ca cb))
      | _ => none
  | .vred op x => some (.vred op x)

/-- Vector expression compilation. -/
def compileVExpr (Γ : TyEnv) : VExpr → Option CVExpr
  | .var x => some (.var x)
  | .load a i =>
      match Γ a with
      | some (.array elt _) => do some (.load (cty elt) a (← compileExpr Γ i))
      | _ => none
  | .splat op e => do some (.splat op (← compileExpr Γ e))
  | .un op a => do some (.un op (← compileVExpr Γ a))
  | .bin op a b => do some (.bin op (← compileVExpr Γ a) (← compileVExpr Γ b))
  | .tern op a b c => do some (.tern op (← compileVExpr Γ a) (← compileVExpr Γ b) (← compileVExpr Γ c))

/-- `UINT64_C(1)` -/
def one64 : CExpr := .const .ulong 1

/-- Statement compilation. -/
def compileStmt (Γ : TyEnv) : Stmt → Option CStmt
  | .skip => some .skip
  | .assign x e => do some (.assign x (← compileExpr Γ e))
  | .store a i e => do some (.store a (← compileExpr Γ i) (← compileExpr Γ e))
  | .seq s₁ s₂ => do some (.seq (← compileStmt Γ s₁) (← compileStmt Γ s₂))
  | .ite c s₁ s₂ => do
      some (.ifThenElse (← compileExpr Γ c) (← compileStmt Γ s₁) (← compileStmt Γ s₂))
  | .loop i lo hi body => do
      let clo ← compileExpr Γ lo
      let chi ← compileExpr Γ hi
      let cbody ← compileStmt Γ body
      some (.forLoop i clo (.binop .lt (.var i) chi) (.binop .add (.var i) one64) cbody)
  | .vassign x e => do some (.vassign x (← compileVExpr Γ e))
  | .vstore a i e =>
      match Γ a with
      | some (.array elt _) => do some (.vstore (cty elt) a (← compileExpr Γ i) (← compileVExpr Γ e))
      | _ => none
  | .loopCond i lo hi c body => do
      let clo ← compileExpr Γ lo
      let chi ← compileExpr Γ hi
      let cc ← compileExpr Γ c
      let cbody ← compileStmt Γ body
      some (.forBrk i clo (.binop .lt (.var i) chi) (.binop .add (.var i) one64) cc cbody)

/-- Function compilation.  Fails unless the IR function passes `Func.check`. -/
def compileFunc (f : Func) : Option CFunc := do
  if !f.check then none
  let body ← compileStmt f.tyEnv f.body
  let ret ← compileExpr f.tyEnv f.ret
  some {
    name := f.name
    params := f.params.map (fun (x, k) => (x, kindC k))
    locals := f.locals.map (fun (x, t) => (x, tyC t))
    body, ret
    retTy := tyC f.retTy
    vlocals := f.vlocals }

end LeanHPC.Compiler
