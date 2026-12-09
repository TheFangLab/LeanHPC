/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# MiniC: semantics

The semantics models the parts of ISO C11 that matter for integer kernels:

* integer promotions (6.3.1.1) and the usual arithmetic conversions (6.3.1.8);
* signed overflow, division by zero, `INT_MIN / -1`, over-wide or negative
  shift amounts, left shift of negative or overflowing signed values
  (6.5.5, 6.5.7) are **undefined behaviour**;
* conversion of an out-of-range value to a signed type is
  implementation-defined (6.3.1.3p3);
* array accesses outside their object and reads of indeterminate (never
  written) objects;
* writing through a pointer to `const`.

All of these make evaluation **stuck** (`none`, or no derivation).  The design
principle is *at least as strict as ISO C*: whenever MiniC assigns a behaviour
to a program, that program is free of undefined/implementation-defined
behaviour in ISO C and ISO C prescribes the same result.  Expressions are pure
and evaluation is deterministic (`CExec.det`).
-/
import LeanHPC.C.Syntax

namespace LeanHPC.C

open Vec

/-! ## Integer arithmetic -/

namespace CIntTy

/-- Integer promotion (C11 6.3.1.1p2): types of rank below `int` become `int`. -/
def promote (t : CIntTy) : CIntTy := if t.rank < CIntTy.int.rank then .int else t

/-- Unsigned type corresponding to a signed type. -/
def toUnsigned : CIntTy → CIntTy
  | .int => .uint
  | t => t

/-- Usual arithmetic conversions on promoted operand types (C11 6.3.1.8p1). -/
def usualArith (t₁ t₂ : CIntTy) : CIntTy :=
  if t₁ = t₂ then t₁
  else if t₁.signed = t₂.signed then (if t₁.rank ≥ t₂.rank then t₁ else t₂)
  else
    let u := if t₁.signed then t₂ else t₁
    let s := if t₁.signed then t₁ else t₂
    if u.rank ≥ s.rank then u
    else if s.width > u.width then s
    else s.toUnsigned

end CIntTy

/-- Conversion of an integer value to type `t` (C11 6.3.1.3): modular for
unsigned targets; for signed targets only defined when the value fits. -/
def convert (t : CIntTy) (v : Int) : Option Int :=
  if t.signed then (if t.inRange v then some v else none) else some (v % (2 ^ t.width : Int))

/-- Result of an arithmetic operation in type `t`: wraps for unsigned types,
undefined behaviour on overflow for signed types. -/
def wrapOrUB (t : CIntTy) (r : Int) : Option Int :=
  if t.signed then (if t.inRange r then some r else none) else some (r % (2 ^ t.width : Int))

/-- Two's complement bit pattern of `v` at width `w`. -/
def toBits (w : Nat) (v : Int) : Nat := (v % (2 ^ w : Int)).toNat

/-- Value of type `t` denoted by the bit pattern `n`. -/
def ofBits (t : CIntTy) (n : Nat) : Int :=
  if t.signed ∧ n ≥ 2 ^ (t.width - 1) then (n : Int) - 2 ^ t.width else n

/-- Non-shift, non-comparison binary operators on operands already converted to
the common type `t`. -/
def arithOp (t : CIntTy) (op : CBinOp) (a b : Int) : Option Int :=
  match op with
  | .add => wrapOrUB t (a + b)
  | .sub => wrapOrUB t (a - b)
  | .mul => wrapOrUB t (a * b)
  | .div => if b = 0 then none else wrapOrUB t (a.tdiv b)
  | .mod => if b = 0 then none else (wrapOrUB t (a.tdiv b)).map (fun _ => a.tmod b)
  | .band => some (ofBits t (toBits t.width a &&& toBits t.width b))
  | .bor => some (ofBits t (toBits t.width a ||| toBits t.width b))
  | .bxor => some (ofBits t (toBits t.width a ^^^ toBits t.width b))
  | _ => none

/-- Comparison operators; the result has type `int`. -/
def cmpOp (op : CBinOp) (a b : Int) : Option Int :=
  let r : Option Bool :=
    match op with
    | .eq => some (a == b) | .ne => some (a != b)
    | .lt => some (decide (a < b)) | .le => some (decide (a ≤ b))
    | .gt => some (decide (a > b)) | .ge => some (decide (a ≥ b))
    | _ => none
  r.map (fun c => if c then 1 else 0)

/-- Shift operators (C11 6.5.7). `t` is the promoted type of the left operand. -/
def shiftOp (t : CIntTy) (op : CBinOp) (a b : Int) : Option Int :=
  if b < 0 ∨ b ≥ t.width then none
  else
    match op with
    | .shl =>
        if t.signed then
          (if a < 0 then none else if t.inRange (a * 2 ^ b.toNat) then some (a * 2 ^ b.toNat) else none)
        else some ((a * 2 ^ b.toNat) % (2 ^ t.width : Int))
    | .shr =>
        if t.signed ∧ a < 0 then none   -- implementation-defined: treated as stuck
        else some (a / 2 ^ b.toNat)
    | _ => none

/-! ## States -/

/-- Runtime values of variables. -/
inductive CVal where
  | int (t : CIntTy) (v : Int)
  /-- pointer into block `b` at element offset `off` -/
  | ptr (b : Nat) (off : Int)
  /-- value of a `simde__m256i` variable -/
  | vec (w : BitVec 256)
  deriving DecidableEq, Repr, Inhabited

/-- A memory block: an array object of `size` elements of type `elt`; `none`
cells are indeterminate. -/
structure CBlock where
  elt : CIntTy
  size : Nat
  data : Nat → Option Int

def CBlock.write (b : CBlock) (i : Nat) (v : Int) : CBlock :=
  { b with data := fun j => if j = i then some v else b.data j }

/-- Number of elements covered by one vector access. -/
def vlenOf (elt : CIntTy) : Nat := 256 / elt.width

/-- Vector store (`lhpc_vstore_*`): element `i + j` receives lane `j`. -/
def CBlock.vwrite (b : CBlock) (i : Nat) (w : BitVec 256) : CBlock :=
  { b with data := fun j =>
      if i ≤ j ∧ j < i + vlenOf b.elt then some ((lane b.elt.width w (j - i)).toNat : Int) else b.data j }

/-- Vector load (`lhpc_vload_*`) of block `b` at element `i`: all elements in
bounds and initialised. -/
def CBlock.vread (b : CBlock) (i : Nat) : Option (BitVec 256) :=
  if i + vlenOf b.elt ≤ b.size ∧ ∀ j < vlenOf b.elt, (b.data (i + j)).isSome then
    some (pack b.elt.width (fun j => ((b.data (i + j)).getD 0).toNat))
  else none

abbrev CMem := Nat → Option CBlock

structure CState where
  env : String → Option CVal
  mem : CMem

def CState.setVar (st : CState) (x : String) (v : CVal) : CState :=
  { st with env := fun y => if y = x then some v else st.env y }

def CState.setBlock (st : CState) (b : Nat) (blk : CBlock) : CState :=
  { st with mem := fun c => if c = b then some blk else st.mem c }

/-- Static typing environment (declared types). -/
abbrev CTyEnv := String → Option CType

/-! ## Static typing of expressions -/

/-- The C type of an (integer-valued) expression. -/
def ctypeOf (Γ : CTyEnv) : CExpr → Option CIntTy
  | .const t v => if t.inRange v then some t else none
  | .var x =>
      match Γ x with
      | some (.int t) => some t
      | _ => none
  | .unop .lnot e => (ctypeOf Γ e).map (fun _ => .int)
  | .unop _ e => (ctypeOf Γ e).map CIntTy.promote
  | .binop op a b => do
      let ta ← ctypeOf Γ a
      let tb ← ctypeOf Γ b
      if op.isShift then some ta.promote
      else if op.isCmp then some .int
      else some (CIntTy.usualArith ta.promote tb.promote)
  | .cast t e => (ctypeOf Γ e).map (fun _ => t)
  | .index a i =>
      match Γ a with
      | some (.ptr elt _) => (ctypeOf Γ i).map (fun _ => elt)
      | _ => none
  | .cond c a b => do
      let _ ← ctypeOf Γ c
      let ta ← ctypeOf Γ a
      let tb ← ctypeOf Γ b
      some (CIntTy.usualArith ta.promote tb.promote)
  | .call1 _ e => (ctypeOf Γ e).map (fun _ => .ulong)
  | .vred _ x => if Γ x = some .m256i then some .uint else none

/-! ## Expression evaluation -/

/-- Evaluation of expressions to a typed integer. -/
def ceval (Γ : CTyEnv) (st : CState) : CExpr → Option (CIntTy × Int)
  | .const t v => if t.inRange v then some (t, v) else none
  | .var x =>
      match Γ x, st.env x with
      | some (.int t), some (.int t' v) => if t' = t then some (t, v) else none
      | _, _ => none
  | .unop op e => do
      let (t, v) ← ceval Γ st e
      match op with
      | .neg => do
          let p := t.promote
          let r ← wrapOrUB p (-v)
          some (p, r)
      | .bnot =>
          let p := t.promote
          some (p, ofBits p (2 ^ p.width - 1 - toBits p.width v))
      | .lnot => some (.int, if v = 0 then 1 else 0)
  | .binop op a b => do
      let (ta, va) ← ceval Γ st a
      let (tb, vb) ← ceval Γ st b
      if op.isShift then
        let p := ta.promote
        let r ← shiftOp p op va vb
        some (p, r)
      else
        let c := CIntTy.usualArith ta.promote tb.promote
        let a' ← convert c va
        let b' ← convert c vb
        if op.isCmp then do
          let r ← cmpOp op a' b'
          some (.int, r)
        else do
          let r ← arithOp c op a' b'
          some (c, r)
  | .cast t e => do
      let (_, v) ← ceval Γ st e
      let r ← convert t v
      some (t, r)
  | .index a i =>
      match Γ a, st.env a with
      | some (.ptr elt _), some (.ptr b off) => do
          let (_, iv) ← ceval Γ st i
          let blk ← st.mem b
          let addr := off + iv
          if blk.elt = elt ∧ 0 ≤ addr ∧ addr < blk.size then do
            let n ← blk.data addr.toNat
            some (elt, n)
          else none
      | _, _ => none
  | .cond c a b => do
      let (_, vc) ← ceval Γ st c
      let ta ← ctypeOf Γ a
      let tb ← ctypeOf Γ b
      let ct := CIntTy.usualArith ta.promote tb.promote
      let (_, v) ← if vc ≠ 0 then ceval Γ st a else ceval Γ st b
      let r ← convert ct v
      some (ct, r)
  | .call1 op e => do
      let (_, v) ← ceval Γ st e
      let r ← op.eval (BitVec.ofNat 64 (toBits 64 v))
      some (.ulong, (r.toNat : Int))
  | .vred op x =>
      match Γ x, st.env x with
      | some .m256i, some (.vec w) => some (.uint, ((op.eval w).toNat : Int))
      | _, _ => none

/-- Evaluation of vector expressions. -/
def cveval (Γ : CTyEnv) (st : CState) : CVExpr → Option (BitVec 256)
  | .var x =>
      match Γ x, st.env x with
      | some .m256i, some (.vec w) => some w
      | _, _ => none
  | .load elt a i =>
      match Γ a, st.env a with
      | some (.ptr elt' _), some (.ptr b off) => do
          let (_, iv) ← ceval Γ st i
          let blk ← st.mem b
          if elt' = elt ∧ blk.elt = elt ∧ 0 ≤ off + iv then blk.vread (off + iv).toNat else none
      | _, _ => none
  | .splat op e => do
      let (_, v) ← ceval Γ st e
      some (op.eval (toBits op.width v))
  | .un op a => do some (op.eval (← cveval Γ st a))
  | .bin op a b => do some (op.eval (← cveval Γ st a) (← cveval Γ st b))
  | .tern op a b c => do some (op.eval (← cveval Γ st a) (← cveval Γ st b) (← cveval Γ st c))

theorem ceval_cast_eq (Γ : CTyEnv) (st : CState) (t : CIntTy) (e : CExpr) :
    ceval Γ st (.cast t e) = (ceval Γ st e).bind (fun p => (convert t p.2).bind (fun r => some (t, r))) := by
  rw [ceval]; rfl

/-! ## Statement execution (big-step) -/

/-- Big-step execution of statements.  A program that would perform undefined
behaviour has no derivation. -/
inductive CExec (Γ : CTyEnv) : CStmt → CState → CState → Prop where
  | skip (st) : CExec Γ .skip st st
  | assign (st) (x : String) (e : CExpr) (t : CIntTy) (te : CIntTy) (v r : Int) :
      Γ x = some (.int t) → ceval Γ st e = some (te, v) → convert t v = some r →
      CExec Γ (.assign x e) st (st.setVar x (.int t r))
  | store (st) (a : String) (i e : CExpr) (elt : CIntTy) (b : Nat) (off : Int)
      (ti te : CIntTy) (iv v r : Int) (blk : CBlock) :
      Γ a = some (.ptr elt false) → st.env a = some (.ptr b off) →
      ceval Γ st i = some (ti, iv) → ceval Γ st e = some (te, v) →
      st.mem b = some blk → blk.elt = elt → 0 ≤ off + iv → off + iv < blk.size →
      convert elt v = some r →
      CExec Γ (.store a i e) st (st.setBlock b (blk.write (off + iv).toNat r))
  | seq (s₁ s₂ st st₁ st₂) : CExec Γ s₁ st st₁ → CExec Γ s₂ st₁ st₂ → CExec Γ (.seq s₁ s₂) st st₂
  | ifTrue (c s₁ s₂ st st') (t : CIntTy) (v : Int) :
      ceval Γ st c = some (t, v) → v ≠ 0 → CExec Γ s₁ st st' → CExec Γ (.ifThenElse c s₁ s₂) st st'
  | ifFalse (c s₁ s₂ st st') (t : CIntTy) :
      ceval Γ st c = some (t, 0) → CExec Γ s₂ st st' → CExec Γ (.ifThenElse c s₁ s₂) st st'
  | whileFalse (c s st) (t : CIntTy) :
      ceval Γ st c = some (t, 0) → CExec Γ (.whileLoop c s) st st
  | whileTrue (c s st st₁ st₂) (t : CIntTy) (v : Int) :
      ceval Γ st c = some (t, v) → v ≠ 0 → CExec Γ s st st₁ → CExec Γ (.whileLoop c s) st₁ st₂ →
      CExec Γ (.whileLoop c s) st st₂
  /-- `for (x = init; c; x = step) s` behaves as `x = init; while (c) { s; x = step; }`
  (MiniC has no `continue`). -/
  | forLoop (x init c step s st st') :
      CExec Γ (.seq (.assign x init) (.whileLoop c (.seq s (.assign x step)))) st st' →
      CExec Γ (.forLoop x init c step s) st st'
  | vassign (st) (x : String) (e : CVExpr) (w : BitVec 256) :
      Γ x = some .m256i → cveval Γ st e = some w → CExec Γ (.vassign x e) st (st.setVar x (.vec w))
  | vstore (st) (elt : CIntTy) (a : String) (i : CExpr) (e : CVExpr) (b : Nat) (off : Int)
      (ti : CIntTy) (iv : Int) (w : BitVec 256) (blk : CBlock) :
      Γ a = some (.ptr elt false) → st.env a = some (.ptr b off) →
      ceval Γ st i = some (ti, iv) → cveval Γ st e = some w →
      st.mem b = some blk → blk.elt = elt → 0 ≤ off + iv → (off + iv).toNat + vlenOf elt ≤ blk.size →
      CExec Γ (.vstore elt a i e) st (st.setBlock b (blk.vwrite (off + iv).toNat w))
  | whileBrkFalse (c b s st) (t : CIntTy) :
      ceval Γ st c = some (t, 0) → CExec Γ (.whileBrk c b s) st st
  /-- `if (!b) break;` taken -/
  | whileBrkBreak (c b s st) (t tb : CIntTy) (v : Int) :
      ceval Γ st c = some (t, v) → v ≠ 0 → ceval Γ st b = some (tb, 0) → CExec Γ (.whileBrk c b s) st st
  | whileBrkTrue (c b s st st₁ st₂) (t tb : CIntTy) (v vb : Int) :
      ceval Γ st c = some (t, v) → v ≠ 0 → ceval Γ st b = some (tb, vb) → vb ≠ 0 →
      CExec Γ s st st₁ → CExec Γ (.whileBrk c b s) st₁ st₂ → CExec Γ (.whileBrk c b s) st st₂
  /-- `for (x = init; c; x = step) { if (!b) break; s }` behaves as
  `x = init; while (c) { if (!b) break; s; x = step; }`: `break` skips the step. -/
  | forBrk (x init c step b s st st') :
      CExec Γ (.seq (.assign x init) (.whileBrk c b (.seq s (.assign x step)))) st st' →
      CExec Γ (.forBrk x init c step b s) st st'

/-- MiniC execution is deterministic. -/
theorem CExec.det {Γ : CTyEnv} {s : CStmt} {st st₁ st₂ : CState}
    (h₁ : CExec Γ s st st₁) (h₂ : CExec Γ s st st₂) : st₁ = st₂ := by
  induction h₁ generalizing st₂ with
  | skip => cases h₂; rfl
  | assign st x e t te v r hx he hc =>
      cases h₂ with
      | assign _ _ _ t' te' v' r' hx' he' hc' =>
        rw [hx] at hx'; cases hx'; rw [he] at he'; cases he'; rw [hc] at hc'; cases hc'; rfl
  | store st a i e elt b off ti te iv v r blk ha hb hi he hm hel h0 h1 hc =>
      cases h₂ with
      | store _ _ _ _ elt' b' off' ti' te' iv' v' r' blk' ha' hb' hi' he' hm' _ _ _ hc' =>
        rw [ha] at ha'; cases ha'; rw [hb] at hb'; cases hb'; rw [hi] at hi'; cases hi'
        rw [he] at he'; cases he'; rw [hm] at hm'; cases hm'
        rw [hc] at hc'; cases hc'; rfl
  | seq s₁ s₂ st st₁ st₂' _ _ ih₁ ih₂ =>
      cases h₂ with
      | seq _ _ _ st₁' _ h₁' h₂' => rw [← ih₁ h₁'] at h₂'; exact ih₂ h₂'
  | ifTrue c s₁ s₂ st st' t v hc hv _ ih =>
      cases h₂ with
      | ifTrue _ _ _ _ _ _ _ _ _ h => exact ih h
      | ifFalse _ _ _ _ _ _ hc' _ => rw [hc] at hc'; cases hc'; exact absurd rfl hv
  | ifFalse c s₁ s₂ st st' t hc _ ih =>
      cases h₂ with
      | ifTrue _ _ _ _ _ _ _ hc' hv' _ => rw [hc] at hc'; cases hc'; exact absurd rfl hv'
      | ifFalse _ _ _ _ _ _ _ h => exact ih h
  | whileFalse c s st t hc =>
      cases h₂ with
      | whileFalse => rfl
      | whileTrue _ _ _ _ _ _ _ hc' hv' _ _ => rw [hc] at hc'; cases hc'; exact absurd rfl hv'
  | whileTrue c s st st₁ st₂' t v hc hv _ _ ih₁ ih₂ =>
      cases h₂ with
      | whileFalse _ _ _ _ hc' => rw [hc] at hc'; cases hc'; exact absurd rfl hv
      | whileTrue _ _ _ st₁' _ _ _ _ _ h₁' h₂' => rw [← ih₁ h₁'] at h₂'; exact ih₂ h₂'
  | forLoop x init c step s st st' _ ih =>
      cases h₂ with
      | forLoop _ _ _ _ _ _ _ h => exact ih h
  | vassign st x e w hx he =>
      cases h₂ with
      | vassign _ _ _ w' _ he' => rw [he] at he'; cases he'; rfl
  | vstore st elt a i e b off ti iv w blk ha hb hi he hm _ _ _ =>
      cases h₂ with
      | vstore _ _ _ _ _ b' off' ti' iv' w' blk' _ hb' hi' he' hm' _ _ _ =>
        rw [hb] at hb'; cases hb'; rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'
        rw [hm] at hm'; cases hm'; rfl
  | whileBrkFalse c b s st t hc =>
      cases h₂ with
      | whileBrkFalse => rfl
      | whileBrkBreak => rfl
      | whileBrkTrue _ _ _ _ _ _ _ _ _ _ hc' hv' _ _ _ _ => rw [hc] at hc'; cases hc'; exact absurd rfl hv'
  | whileBrkBreak c b s st t tb v hc hv hb =>
      cases h₂ with
      | whileBrkFalse => rfl
      | whileBrkBreak => rfl
      | whileBrkTrue _ _ _ _ _ _ _ _ _ _ _ _ hb' hvb' _ _ => rw [hb] at hb'; cases hb'; exact absurd rfl hvb'
  | whileBrkTrue c b s st st₁ st₂' t tb v vb hc hv hb hvb _ _ ih₁ ih₂ =>
      cases h₂ with
      | whileBrkFalse _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'; exact absurd rfl hv
      | whileBrkBreak _ _ _ _ _ _ _ _ _ hb' => rw [hb] at hb'; cases hb'; exact absurd rfl hvb
      | whileBrkTrue _ _ _ _ st₁' _ _ _ _ _ _ _ _ _ h₁' h₂' => rw [← ih₁ h₁'] at h₂'; exact ih₂ h₂'
  | forBrk x init c step b s st st' _ ih =>
      cases h₂ with
      | forBrk _ _ _ _ _ _ _ _ h => exact ih h

/-! ## Functions -/

/-- Declared types of a function's names. -/
def CFunc.tyEnv (f : CFunc) : CTyEnv := fun x =>
  match f.params.lookup x with
  | some t => some t
  | none =>
    match f.locals.lookup x with
    | some t => some (.int t)
    | none => if x ∈ f.vlocals then some .m256i else none

/-- Does an argument value fit a parameter type?  Integer arguments must be
values of the parameter type; pointer parameters take pointer arguments. -/
def cargOK : CType → CVal → Bool
  | .int t, .int t' v => t' == t && decide (t.inRange v)
  | .ptr _ _, .ptr _ _ => true
  | _, _ => false

/-- Initial environment of a call: parameter `x` denotes the argument at `x`'s
position.  Locals are absent (indeterminate). -/
def initEnv (ps : List (String × CType)) (args : List CVal) : Option (String → Option CVal) :=
  if ps.length = args.length ∧ (ps.zip args).all (fun (p, a) => cargOK p.2 a) then
    some (fun x => ((ps.map Prod.fst).zip args).lookup x)
  else none

/-- A complete call of `f` on `args` with initial memory `mem` returns `(t, r)`
and leaves memory `mem'`.  Locals start indeterminate. -/
inductive CFunc.Run (f : CFunc) (args : List CVal) (mem : CMem) : CIntTy × Int → CMem → Prop where
  | intro (env : String → Option CVal) (st' : CState) (t : CIntTy) (v r : Int) :
      initEnv f.params args = some env →
      CExec f.tyEnv f.body ⟨env, mem⟩ st' →
      ceval f.tyEnv st' f.ret = some (t, v) →
      convert f.retTy v = some r →
      CFunc.Run f args mem (f.retTy, r) st'.mem

end LeanHPC.C
