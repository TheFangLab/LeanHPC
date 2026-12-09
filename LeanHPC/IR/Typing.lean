/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Core IR: static typing and well-formedness

A single typing environment maps every name to a `ParamKind` (scalar or
array), so scalars and arrays can never share a name.

Besides typing, `checkStmt` enforces the *loop discipline* that makes the
translation of `loop` to a C `for` loop sound:

* the loop counter is not assigned in the body;
* the upper bound `hi` contains no array reads, does not mention the counter,
  and mentions no variable assigned in the body (so re-evaluating `hi` at each
  C iteration yields the same value the IR evaluated once).
-/
import LeanHPC.IR.Inversion

namespace LeanHPC.IR

/-- Typing environment: kind of every name in scope. -/
abbrev TyEnv := String → Option ParamKind

def unTy : UnOp → Ty → Option Ty
  | .bnot, .int t => some (.int t)
  | .neg, .int t => some (.int t)
  | .lnot, .bool => some .bool
  | .bitop _, .int .u64 => some (.int .u64)
  | _, _ => none

/-- Scalar expressions never have the vector type. -/
def nonVec : Ty → Option Ty
  | .v256 => none
  | t => some t

@[simp] theorem nonVec_eq (t t' : Ty) : nonVec t = some t' ↔ t' = t ∧ t ≠ .v256 := by
  cases t <;> simp [nonVec] <;> exact eq_comm

def binTy : BinOp → Ty → Ty → Option Ty
  | op, .int t, .int t' => if t = t' then (if op.isCmp then some .bool else some (.int t)) else none
  | op, .bool, .bool =>
      match op with
      | .band | .bor | .bxor | .eq | .ne => some .bool
      | _ => none
  | _, _, _ => none

/-- Type inference for expressions. -/
def typeOf (Γ : TyEnv) : Expr → Option Ty
  | .var x =>
      match Γ x with
      | some (.scalar t) => nonVec t
      | _ => none
  | .lit v => nonVec v.ty
  | .un op e => do unTy op (← typeOf Γ e)
  | .bin op a b => do binTy op (← typeOf Γ a) (← typeOf Γ b)
  | .cast t e => do
      let _ ← typeOf Γ e
      some (.int t)
  | .load a i =>
      match Γ a with
      | some (.array elt _) => if typeOf Γ i = some (.int .u64) then some (.int elt) else none
      | _ => none
  | .select c a b =>
      if typeOf Γ c = some .bool then
        match typeOf Γ a with
        | some ta => if typeOf Γ b = some ta then some ta else none
        | none => none
      else none
  | .vred _ x =>
      match Γ x with
      | some .vec => some (.int .u32)
      | _ => none

/-- Well-typedness of vector expressions (all have type `v256`). -/
def vcheck (Γ : TyEnv) : VExpr → Bool
  | .var x => Γ x == some .vec
  | .load a i =>
      match Γ a with
      | some (.array _ _) => typeOf Γ i == some (.int .u64)
      | _ => false
  | .splat op e => typeOf Γ e == some (.int (splatTy op))
  | .un _ a => vcheck Γ a
  | .bin _ a b => vcheck Γ a && vcheck Γ b
  | .tern _ a b c => vcheck Γ a && vcheck Γ b && vcheck Γ c

/-- Variables read by an expression. -/
def Expr.vars : Expr → List String
  | .var x => [x]
  | .lit _ => []
  | .un _ e => e.vars
  | .bin _ a b => a.vars ++ b.vars
  | .cast _ e => e.vars
  | .load _ i => i.vars
  | .select c a b => c.vars ++ a.vars ++ b.vars
  | .vred _ x => [x]

/-- Does the expression read memory? -/
def Expr.hasLoad : Expr → Bool
  | .var _ | .lit _ => false
  | .un _ e => e.hasLoad
  | .bin _ a b => a.hasLoad || b.hasLoad
  | .cast _ e => e.hasLoad
  | .load _ _ => true
  | .select c a b => c.hasLoad || a.hasLoad || b.hasLoad
  | .vred _ _ => false

/-- Local variables possibly assigned by a statement (including loop counters). -/
def Stmt.assigned : Stmt → List String
  | .skip => []
  | .assign x _ => [x]
  | .store _ _ _ => []
  | .seq s₁ s₂ => s₁.assigned ++ s₂.assigned
  | .ite _ s₁ s₂ => s₁.assigned ++ s₂.assigned
  | .loop i _ _ body => i :: body.assigned
  | .vassign x _ => [x]
  | .vstore _ _ _ => []
  | .loopCond i _ _ _ body => i :: body.assigned

/-- Type checking and well-formedness of statements. -/
def checkStmt (Γ : TyEnv) : Stmt → Bool
  | .skip => true
  | .assign x e =>
      match Γ x with
      | some (.scalar t) => typeOf Γ e == some t
      | _ => false
  | .store a i e =>
      match Γ a with
      | some (.array elt true) => typeOf Γ i == some (.int .u64) && typeOf Γ e == some (.int elt)
      | _ => false
  | .seq s₁ s₂ => checkStmt Γ s₁ && checkStmt Γ s₂
  | .ite c s₁ s₂ => typeOf Γ c == some .bool && checkStmt Γ s₁ && checkStmt Γ s₂
  | .loop i lo hi body =>
      Γ i == some (.scalar (.int .u64)) &&
      typeOf Γ lo == some (.int .u64) &&
      typeOf Γ hi == some (.int .u64) &&
      !hi.hasLoad &&
      !(hi.vars.contains i) &&
      !(body.assigned.contains i) &&
      hi.vars.all (fun x => !(body.assigned.contains x)) &&
      checkStmt Γ body
  | .vassign x e => Γ x == some .vec && vcheck Γ e
  | .vstore a i e =>
      match Γ a with
      | some (.array _ true) => typeOf Γ i == some (.int .u64) && vcheck Γ e
      | _ => false
  | .loopCond i lo hi c body =>
      Γ i == some (.scalar (.int .u64)) &&
      typeOf Γ lo == some (.int .u64) &&
      typeOf Γ hi == some (.int .u64) &&
      !hi.hasLoad &&
      !(hi.vars.contains i) &&
      !(body.assigned.contains i) &&
      hi.vars.all (fun x => !(body.assigned.contains x)) &&
      typeOf Γ c == some .bool &&
      checkStmt Γ body

/-- The typing environment of a function (parameters then locals). -/
def Func.tyEnv (f : Func) : TyEnv := fun x =>
  match f.params.lookup x with
  | some k => some k
  | none =>
    match f.locals.lookup x with
    | some t => some (.scalar t)
    | none => if x ∈ f.vlocals then some .vec else none

/-- All names declared by a function. -/
def Func.names (f : Func) : List String := f.params.map Prod.fst ++ f.locals.map Prod.fst ++ f.vlocals

/-- Well-formedness of a function: distinct names, well-typed body and result,
and a scalar result type. -/
def Func.check (f : Func) : Bool :=
  f.names.Nodup && checkStmt f.tyEnv f.body && typeOf f.tyEnv f.ret == some f.retTy &&
    f.params.all (fun p => p.2 != .scalar .v256)

/-- Scalar expressions never have the vector type. -/
theorem typeOf_ne_v256 (Γ : TyEnv) : ∀ (e : Expr) (t : Ty), typeOf Γ e = some t → t ≠ .v256 := by
  intro e
  induction e with
  | var x =>
    intro t h; simp only [typeOf] at h; split at h
    · exact ((nonVec_eq _ _).1 h).1 ▸ ((nonVec_eq _ _).1 h).2
    · simp at h
  | lit v => intro t h; simp only [typeOf] at h; exact ((nonVec_eq _ _).1 h).1 ▸ ((nonVec_eq _ _).1 h).2
  | un op e ih =>
    intro t h; simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t0, -, h⟩ := h
    cases op with
    | bitop b => cases t0 with
      | int t1 => cases t1 <;> simp [unTy] at h; subst h; simp
      | _ => simp [unTy] at h
    | _ => cases t0 <;> simp [unTy] at h <;> subst h <;> simp
  | bin op a b iha ihb =>
    intro t h; simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ta, -, tb, -, h⟩ := h
    cases ta <;> cases tb <;> simp [binTy] at h
    · obtain ⟨-, h⟩ := h; split at h <;> simp at h <;> subst h <;> simp
    · split at h <;> simp at h <;> subst h <;> simp
  | cast t' e ih =>
    intro t h; simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; simp at h; subst h; simp
  | load a i ih =>
    intro t h; simp only [typeOf] at h
    split at h
    · split at h <;> simp at h; subst h; simp
    · simp at h
  | select c a b ihc iha ihb =>
    intro t h; simp only [typeOf] at h
    split at h
    · split at h
      · rename_i ta hta; split at h <;> simp at h; subst h; exact iha _ hta
      · simp at h
    · simp at h
  | vred op x =>
    intro t h; simp only [typeOf] at h; split at h <;> simp at h; subst h; simp

/-- Array names of a function are parameters. -/
theorem Func.tyEnv_array {f : Func} {x : String} {e : IntTy} {m : Bool}
    (h : f.tyEnv x = some (.array e m)) : f.params.lookup x = some (.array e m) := by
  simp only [Func.tyEnv] at h
  split at h
  · exact h ▸ (by assumption)
  · split at h
    · simp at h
    · split at h <;> simp at h

end LeanHPC.IR
