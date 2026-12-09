/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Core IR: big-step functional semantics

`eval` and `exec` are total functions returning `Option`; `none` means the
program *went wrong* (a runtime error which, in C, would be undefined
behaviour).  The loop construct is counted, so `exec` is structurally recursive
and needs no fuel: every IR program terminates.
-/
import LeanHPC.IR.Syntax

namespace LeanHPC.IR

/-- A buffer: element type, length and (possibly uninitialised) cells. -/
structure Buf where
  elt : IntTy
  size : Nat
  data : Nat → Option Val

namespace Buf

/-- Functional update of one cell. -/
def write (b : Buf) (i : Nat) (v : Val) : Buf :=
  { b with data := fun j => if j = i then some v else b.data j }

/-- A buffer of length `n` initialised from a list (missing cells are uninitialised). -/
def ofList (elt : IntTy) (xs : List Val) : Buf :=
  { elt, size := xs.length, data := fun i => xs[i]? }

/-- A buffer of length `n` with every cell uninitialised. -/
def uninit (elt : IntTy) (n : Nat) : Buf := { elt, size := n, data := fun _ => none }

/-- Read back the first `n` cells (for testing / extraction of results). -/
def toList (b : Buf) : List (Option Val) := (List.range b.size).map b.data

/-- Number of elements covered by one vector access (`256 / width`). -/
def vlen (b : Buf) : Nat := 256 / b.elt.width

/-- Vector read of `vlen` elements from `i`: all must be in bounds and initialised. -/
def vread (b : Buf) (i : Nat) : Option (BitVec 256) :=
  if i + b.vlen ≤ b.size ∧ ∀ j < b.vlen, (b.data (i + j)).isSome then
    some (Vec.pack b.elt.width (fun j => ((b.data (i + j)).map Val.toNat).getD 0))
  else none

/-- Vector write of the lanes of `x` to elements `i … i + vlen - 1`. -/
def vwrite (b : Buf) (i : Nat) (x : BitVec 256) : Buf :=
  { b with data := fun j =>
      if i ≤ j ∧ j < i + b.vlen then some (Val.ofNat b.elt (Vec.lane b.elt.width x (j - i)).toNat) else b.data j }

@[simp] theorem vwrite_elt (b : Buf) (i : Nat) (x : BitVec 256) : (b.vwrite i x).elt = b.elt := rfl
@[simp] theorem vwrite_size (b : Buf) (i : Nat) (x : BitVec 256) : (b.vwrite i x).size = b.size := rfl

@[simp] theorem write_elt (b : Buf) (i : Nat) (v : Val) : (b.write i v).elt = b.elt := rfl
@[simp] theorem write_size (b : Buf) (i : Nat) (v : Val) : (b.write i v).size = b.size := rfl
@[simp] theorem write_data (b : Buf) (i j : Nat) (v : Val) :
    (b.write i v).data j = if j = i then some v else b.data j := rfl

end Buf

/-- Program state: local scalar variables and array parameters. -/
structure State where
  locals : String → Option Val
  arrs : String → Option Buf

namespace State

def setLocal (st : State) (x : String) (v : Val) : State :=
  { st with locals := fun y => if y = x then some v else st.locals y }

def setArr (st : State) (a : String) (b : Buf) : State :=
  { st with arrs := fun y => if y = a then some b else st.arrs y }

@[simp] theorem setLocal_locals (st : State) (x y : String) (v : Val) :
    (st.setLocal x v).locals y = if y = x then some v else st.locals y := rfl
@[simp] theorem setLocal_arrs (st : State) (x : String) (v : Val) :
    (st.setLocal x v).arrs = st.arrs := rfl
@[simp] theorem setArr_locals (st : State) (a : String) (b : Buf) :
    (st.setArr a b).locals = st.locals := rfl
@[simp] theorem setArr_arrs (st : State) (a y : String) (b : Buf) :
    (st.setArr a b).arrs y = if y = a then some b else st.arrs y := rfl

end State

/-! ## Operators -/

/-- Integer arithmetic/bitwise operators at width `w` (`none` = runtime error). -/
def arithBV (op : BinOp) {w : Nat} (x y : BitVec w) : Option (BitVec w) :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x / y)
  | .mod => if y = 0 then none else some (x % y)
  | .band => some (x &&& y)
  | .bor => some (x ||| y)
  | .bxor => some (x ^^^ y)
  | .shl => if y.toNat < w then some (x <<< y.toNat) else none
  | .shr => if y.toNat < w then some (x >>> y.toNat) else none
  | _ => none

/-- Unsigned comparisons at width `w`. -/
def cmpBV (op : BinOp) {w : Nat} (x y : BitVec w) : Option Bool :=
  match op with
  | .eq => some (x == y)
  | .ne => some (x != y)
  | .lt => some (x.ult y)
  | .le => some (x.ule y)
  | _ => none

/-- A binary operator at width `w`, wrapping the result with constructor `mk`. -/
def binBV (op : BinOp) {w : Nat} (mk : BitVec w → Val) (x y : BitVec w) : Option Val :=
  if op.isCmp then (cmpBV op x y).map Val.bool else (arithBV op x y).map mk

/-- Boolean binary operators. -/
def binBool (op : BinOp) (a b : Bool) : Option Val :=
  match op with
  | .band => some (.bool (a && b))
  | .bor => some (.bool (a || b))
  | .bxor => some (.bool (a ^^ b))
  | .eq => some (.bool (a == b))
  | .ne => some (.bool (a != b))
  | _ => none

def evalBin (op : BinOp) : Val → Val → Option Val
  | .u8 x, .u8 y => binBV op .u8 x y
  | .u16 x, .u16 y => binBV op .u16 x y
  | .u32 x, .u32 y => binBV op .u32 x y
  | .u64 x, .u64 y => binBV op .u64 x y
  | .bool a, .bool b => binBool op a b
  | _, _ => none

def evalUn : UnOp → Val → Option Val
  | .bnot, .u8 x => some (.u8 (~~~x))
  | .bnot, .u16 x => some (.u16 (~~~x))
  | .bnot, .u32 x => some (.u32 (~~~x))
  | .bnot, .u64 x => some (.u64 (~~~x))
  | .neg, .u8 x => some (.u8 (-x))
  | .neg, .u16 x => some (.u16 (-x))
  | .neg, .u32 x => some (.u32 (-x))
  | .neg, .u64 x => some (.u64 (-x))
  | .lnot, .bool b => some (.bool (!b))
  | .bitop op, .u64 x => (op.eval x).map Val.u64
  | _, _ => none

/-- Integer conversion: the target value is the source value modulo `2^w`. -/
def evalCast (t : IntTy) (v : Val) : Val := Val.ofNat t v.toNat

/-! ## Expressions and statements -/

/-- Expression evaluation. -/
def eval (st : State) : Expr → Option Val
  | .var x => st.locals x
  | .lit v => some v
  | .un op e => do evalUn op (← eval st e)
  | .bin op a b => do evalBin op (← eval st a) (← eval st b)
  | .cast t e => do
      let v ← eval st e
      -- casts apply to integers and booleans alike
      some (evalCast t v)
  | .load a i => do
      let buf ← st.arrs a
      let .u64 iv ← eval st i | none
      if iv.toNat < buf.size then buf.data iv.toNat else none
  | .select c a b => do
      let .bool cv ← eval st c | none
      let va ← eval st a
      let vb ← eval st b
      some (if cv then va else vb)
  | .vred op x =>
      match st.locals x with
      | some (.v256 w) => some (.u32 (op.eval w))
      | _ => none

/-- Scalar type broadcast by a splat. -/
def splatTy : Vec.VSplatOp → IntTy
  | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64

/-- Vector expression evaluation. -/
def veval (st : State) : VExpr → Option (BitVec 256)
  | .var x =>
      match st.locals x with
      | some (.v256 w) => some w
      | _ => none
  | .load a i => do
      let buf ← st.arrs a
      let .u64 iv ← eval st i | none
      buf.vread iv.toNat
  | .splat op e => do
      let v ← eval st e
      if v.ty = .int (splatTy op) then some (op.eval v.toNat) else none
  | .un op a => do some (op.eval (← veval st a))
  | .bin op a b => do some (op.eval (← veval st a) (← veval st b))
  | .tern op a b c => do some (op.eval (← veval st a) (← veval st b) (← veval st c))

/-- Iterate a loop body for `n` iterations with counter values `k, k+1, …`; the
counter variable `i` is set before each iteration and holds the final counter
value afterwards (as in C). -/
def execLoop (body : State → Option State) (i : String) : BitVec 64 → Nat → State → Option State
  | k, 0, st => some (st.setLocal i (.u64 k))
  | k, n + 1, st => do
      let st' ← body (st.setLocal i (.u64 k))
      execLoop body i (k + 1) n st'

/-- Iterate an early-exit loop body for at most `n` iterations: before each
iteration the condition is evaluated with the counter set; `false` stops the
loop in that state, `true` runs the body, anything else is an error. -/
def execLoopCond (body : State → Option State) (cond : State → Option Val) (i : String) :
    BitVec 64 → Nat → State → Option State
  | k, 0, st => some (st.setLocal i (.u64 k))
  | k, n + 1, st =>
      match cond (st.setLocal i (.u64 k)) with
      | some (.bool true) => do
          let st' ← body (st.setLocal i (.u64 k))
          execLoopCond body cond i (k + 1) n st'
      | some (.bool false) => some (st.setLocal i (.u64 k))
      | _ => none

/-- Statement execution. -/
def exec : Stmt → State → Option State
  | .skip, st => some st
  | .assign x e, st => do
      let v ← eval st e
      some (st.setLocal x v)
  | .store a i e, st => do
      let buf ← st.arrs a
      let .u64 iv ← eval st i | none
      let v ← eval st e
      if iv.toNat < buf.size ∧ v.ty = .int buf.elt then
        some (st.setArr a (buf.write iv.toNat v))
      else none
  | .seq s₁ s₂, st => do
      let st' ← exec s₁ st
      exec s₂ st'
  | .ite c s₁ s₂, st => do
      let .bool b ← eval st c | none
      if b then exec s₁ st else exec s₂ st
  | .loop i lo hi body, st => do
      let .u64 l ← eval st lo | none
      let .u64 h ← eval st hi | none
      execLoop (exec body) i l (h.toNat - l.toNat) st
  | .vassign x e, st => do
      let w ← veval st e
      some (st.setLocal x (.v256 w))
  | .vstore a i e, st => do
      let buf ← st.arrs a
      let .u64 iv ← eval st i | none
      let w ← veval st e
      if iv.toNat + buf.vlen ≤ buf.size then some (st.setArr a (buf.vwrite iv.toNat w)) else none
  | .loopCond i lo hi c body, st => do
      let .u64 l ← eval st lo | none
      let .u64 h ← eval st hi | none
      execLoopCond (exec body) (fun s => eval s c) i l (h.toNat - l.toNat) st

/-! ## Functions -/

/-- Actual arguments of a function call. -/
inductive Arg where
  | scalar (v : Val)
  | array (b : Buf)

/-- The empty state. -/
def State.empty : State := ⟨fun _ => none, fun _ => none⟩

/-- Does an argument fit a parameter kind? -/
def argOK : ParamKind → Arg → Bool
  | .scalar t, .scalar v => v.ty == t
  | .array elt _, .array b => b.elt == elt
  | _, _ => false

/-- Initial state of a call: parameter `x` denotes the argument at `x`'s position.
Fails on arity or kind/type mismatch. -/
def initState (ps : List (String × ParamKind)) (as : List Arg) : Option State :=
  if ps.length = as.length ∧ (ps.zip as).all (fun (p, a) => argOK p.2 a) then
    some {
      locals := fun x =>
        match ((ps.map Prod.fst).zip as).lookup x with
        | some (.scalar v) => some v
        | _ => none
      arrs := fun x =>
        match ((ps.map Prod.fst).zip as).lookup x with
        | some (.array b) => some b
        | _ => none }
  else none

/-- Run a function: returns the result value and the final state (whose arrays
hold the final contents of the buffers). -/
def Func.run (f : Func) (args : List Arg) : Option (Val × State) := do
  let st ← initState f.params args
  let st' ← exec f.body st
  let v ← eval st' f.ret
  some (v, st')

end LeanHPC.IR
