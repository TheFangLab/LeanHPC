/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of expression compilation

`Rel Γ blk st cst` relates an IR state to a MiniC state:

* every defined IR local holds a value of its declared type and the C variable
  of the same name holds the C image of that value;
* every IR array parameter `a` is a C pointer to offset 0 of memory block
  `blk a`, whose cells hold the C images of the IR cells (blocks of distinct
  arrays are distinct — this is what justifies `restrict`).

`compileExpr_correct`: if an IR expression evaluates to `v`, its compiled form
evaluates under MiniC to the C image of `v` (in particular it does not get stuck,
i.e. it performs no undefined behaviour).
-/
import LeanHPC.Compiler.ExprSim

set_option linter.unusedSimpArgs false

namespace LeanHPC.Compiler

open IR C

/-- The C image of an IR value. -/
def valC (v : Val) : CVal := .int (tyC v.ty) v.toNat

/-- Simulation relation between IR and MiniC states. -/
structure Rel (Γ : TyEnv) (blk : String → Nat) (st : IR.State) (cst : CState) : Prop where
  locals : ∀ x v, st.locals x = some v →
    (Γ x = some (.scalar v.ty) ∧ cst.env x = some (valC v)) ∨
    (∃ w, v = .v256 w ∧ Γ x = some .vec ∧ cst.env x = some (.vec w))
  arrs : ∀ a elt m, Γ a = some (.array elt m) → ∃ buf cb, st.arrs a = some buf ∧ buf.elt = elt ∧
    cst.env a = some (.ptr (blk a) 0) ∧ cst.mem (blk a) = some cb ∧ cb.elt = cty elt ∧
    cb.size = buf.size ∧
    (∀ i, i < buf.size → cb.data i = (buf.data i).map (fun v => (v.toNat : Int))) ∧
    (∀ i v, i < buf.size → buf.data i = some v → v.ty = .int elt)
  inj : ∀ a a' elt elt' m m', Γ a = some (.array elt m) → Γ a' = some (.array elt' m') →
    blk a = blk a' → a = a'

/-! ## Small facts -/

theorem tyC_int (t : IntTy) : tyC (.int t) = cty t := rfl

theorem cty_unsigned (t : IntTy) : (cty t).signed = false := by cases t <;> rfl

theorem cty_width (t : IntTy) : (cty t).width = t.width := by cases t <;> rfl

theorem tyC_inRange (t : Ty) (v : Val) (h : v.ty = t) (hs : t ≠ .v256) : (tyC t).inRange (v.toNat : Int) := by
  have := Val.toNat_lt v
  cases t with
  | int t =>
    have h' := this t h
    cases t <;> simp [tyC, cty, CIntTy.inRange, CIntTy.min, CIntTy.max, CIntTy.signed, IntTy.width,
      CIntTy.width] at h' ⊢ <;> omega
  | bool =>
    cases v <;> simp [Val.ty] at h
    rename_i b; cases b <;> decide
  | v256 => exact absurd rfl hs

theorem convert_tyC (t : Ty) (v : Val) (h : v.ty = t) (hs : t ≠ .v256) :
    convert (tyC t) (v.toNat : Int) = some (v.toNat : Int) := by
  cases t with
  | int t =>
    have h' := Val.toNat_lt v t h
    have hw := cty_width t
    simp only [tyC, convert, cty_unsigned, Bool.false_eq_true, ite_false, Option.some.injEq]
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    rw [hw]; exact_mod_cast h'
  | bool =>
    cases v <;> simp [Val.ty] at h
    rename_i b; cases b <;> decide
  | v256 => exact absurd rfl hs

theorem ofNat_toBits64 (x : BitVec 64) : BitVec.ofNat 64 (toBits 64 (x.toNat : Int)) = x := by
  rw [toBits_natCast x.isLt]; simp

theorem cty_promote_wide (t : IntTy) (h : t.wide = true) : (cty t).promote = cty t := by
  cases t <;> simp_all [IntTy.wide, cty, CIntTy.promote, CIntTy.rank]

theorem usualArith_self (t : CIntTy) : CIntTy.usualArith t t = t := by
  simp [CIntTy.usualArith]

/-! ## Static C type of compiled expressions -/

theorem ctypeOf_compileArith {Γ : CTyEnv} {ca cb : CExpr} (t : IntTy) (op : BinOp)
    (hcmp : op.isCmp = false) (ha : ctypeOf Γ ca = some (cty t)) (hb : ctypeOf Γ cb = some (cty t)) :
    ctypeOf Γ (compileArith t (cbinop op) ca cb) = some (cty t) := by
  cases t <;> cases op <;> simp [BinOp.isCmp] at hcmp <;>
    simp [compileArith, IntTy.wide, ctypeOf, ha, hb, cty, cbinop, CBinOp.isShift, CBinOp.isCmp,
      CIntTy.promote, CIntTy.rank, usualArith_self]

theorem ctypeOf_compileUnInt {Γ : CTyEnv} {ce : CExpr} (t : IntTy) (op : CUnOp) (hop : op ≠ .lnot)
    (h : ctypeOf Γ ce = some (cty t)) :
    ctypeOf Γ (compileUnInt t op ce) = some (cty t) := by
  cases t <;> cases op <;> simp at hop <;>
    simp [compileUnInt, IntTy.wide, ctypeOf, h, cty, CIntTy.promote, CIntTy.rank]

theorem compileExpr_ctype (Γ : TyEnv) :
    ∀ (e : Expr) (ce : CExpr) (t : Ty), compileExpr Γ e = some ce → typeOf Γ e = some t →
      ctypeOf (cTyEnv Γ) ce = some (tyC t) := by
  intro e
  induction e with
  | var x =>
    intro ce t hc ht
    simp only [compileExpr, Option.some.injEq] at hc; subst hc
    simp only [typeOf] at ht
    split at ht
    · rename_i t0 hΓ
      obtain ⟨rfl, -⟩ := (nonVec_eq _ _).1 ht
      simp [ctypeOf, cTyEnv, kindC, hΓ]
    · simp at ht
  | lit v =>
    intro ce t hc ht
    simp only [compileExpr, Option.some.injEq] at hc; subst hc
    simp only [typeOf] at ht; obtain ⟨rfl, hs⟩ := (nonVec_eq _ _).1 ht
    simp [ctypeOf, tyC_inRange v.ty v rfl hs]
  | un op e ih =>
    intro ce t hc ht
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce0, hce0, hc⟩ := hc
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨t0, ht0, ht⟩ := ht
    have ih0 := ih ce0 t0 hce0 ht0
    rw [ht0] at hc
    cases op
    case bitop b =>
      cases t0 with
      | int t1 => cases t1 <;> simp [unTy] at ht hc; subst ht hc; simp [ctypeOf, ih0, tyC, cty]
      | _ => simp [unTy] at ht
    all_goals (cases t0 <;> simp [unTy] at ht hc <;> subst ht hc)
    · exact ctypeOf_compileUnInt _ _ (by decide) ih0
    · exact ctypeOf_compileUnInt _ _ (by decide) ih0
    · simp [ctypeOf, ih0, tyC]
  | bin op a b iha ihb =>
    intro ce t hc ht
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ca, hca, cb, hcb, hc⟩ := hc
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨ta, hta, tb, htb, ht⟩ := ht
    have iha' := iha ca ta hca hta
    have ihb' := ihb cb tb hcb htb
    rw [hta] at hc
    cases ta <;> cases tb <;> simp [binTy] at ht
    · rename_i t1 t2
      obtain ⟨rfl, ht⟩ := ht
      cases hcmp : op.isCmp <;> simp [hcmp] at ht hc <;> subst ht hc
      · exact ctypeOf_compileArith t1 op hcmp iha' ihb'
      · cases op <;> simp [BinOp.isCmp] at hcmp <;>
          simp [ctypeOf, iha', ihb', tyC, cbinop, CBinOp.isShift, CBinOp.isCmp]
    · simp at hc; subst hc
      cases op <;> simp at ht <;> subst ht <;>
        simp [ctypeOf, iha', ihb', tyC, cbinop, CBinOp.isShift, CBinOp.isCmp]
  | cast t e ih =>
    intro ce t' hc ht
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce0, hce0, hc⟩ := hc
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨t0, ht0, ht⟩ := ht
    simp at ht; subst ht
    rw [ht0] at hc
    have ih0 := ih ce0 t0 hce0 ht0
    by_cases h : t0 = .int t
    · simp [h] at hc; subst hc; subst h; exact ih0
    · simp [h] at hc; subst hc; simp [ctypeOf, ih0, tyC]
  | load a i ih =>
    intro ce t hc ht
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ci, hci, hc⟩ := hc
    simp at hc; subst hc
    simp only [typeOf] at ht
    split at ht
    · rename_i elt m hΓ
      split at ht
      · rename_i hti
        simp at ht; subst ht
        simp [ctypeOf, cTyEnv, hΓ, kindC, ih ci _ hci hti, tyC]
      · simp at ht
    · simp at ht
  | select c a b ihc iha ihb =>
    intro ce t hc ht
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨cc, hcc, ca, hca, cb, hcb, hc⟩ := hc
    simp only [typeOf] at ht
    split at ht
    · rename_i htc
      split at ht
      · rename_i ta hta
        split at ht
        · rename_i htb
          simp at ht; subst ht
          rw [hta] at hc
          have ihc' := ihc cc _ hcc htc
          have iha' := iha ca _ hca hta
          have ihb' := ihb cb _ hcb htb
          cases ta with
          | int t =>
            cases t <;> simp [IntTy.wide] at hc <;> subst hc <;>
              simp [ctypeOf, ihc', iha', ihb', tyC, cty, CIntTy.promote, CIntTy.rank, CIntTy.usualArith]
          | bool => simp at hc; subst hc; simp [ctypeOf, ihc', iha', ihb', tyC]
          | v256 => exact absurd rfl (typeOf_ne_v256 Γ a _ hta)
        · simp at ht
      · simp at ht
    · simp at ht
  | vred op x =>
    intro ce t hc ht
    simp only [compileExpr, Option.some.injEq] at hc; subst hc
    simp only [typeOf] at ht
    split at ht
    · rename_i hΓ; simp at ht; subst ht; simp [ctypeOf, cTyEnv, hΓ, kindC, tyC, cty]
    · simp at ht

/-! ## Expression simulation -/

theorem lnot_sim {Γ : CTyEnv} {cst : CState} {ce : CExpr} (b : Bool)
    (h : ceval Γ cst ce = some (.uchar, ((Val.bool b).toNat : Int))) :
    ceval Γ cst (.cast .uchar (.unop .lnot ce)) = some (.uchar, ((Val.bool (!b)).toNat : Int)) := by
  cases b <;> simp [ceval, h, Val.toNat, convert, CIntTy.signed, CIntTy.width]

theorem evalCast_toNat_of_ty (t : IntTy) (v : Val) (h : v.ty = .int t) :
    (evalCast t v).toNat = v.toNat := by
  simp only [evalCast, Val.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Val.toNat_lt v t h)

theorem select_conv (t : Ty) (v : Val) (h : v.ty = t) (hs : t ≠ .v256) :
    convert (CIntTy.usualArith (tyC t).promote (tyC t).promote) (v.toNat : Int) = some (v.toNat : Int) := by
  have hr := tyC_inRange t v h hs
  rw [usualArith_self]
  cases t with
  | int t =>
    cases t <;> simp [tyC, cty, CIntTy.promote, CIntTy.rank, convert, CIntTy.signed, CIntTy.inRange,
      CIntTy.min, CIntTy.max, CIntTy.width] at hr ⊢ <;> first | omega | (rw [Int.emod_eq_of_lt] <;> omega)
  | bool =>
    simp [tyC, CIntTy.promote, CIntTy.rank, convert, CIntTy.signed, CIntTy.inRange, CIntTy.min,
      CIntTy.max, CIntTy.width] at hr ⊢
    omega
  | v256 => exact absurd rfl hs

theorem compileExpr_correct {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) :
    ∀ (e : Expr) (ce : CExpr) (t : Ty) (v : Val), compileExpr Γ e = some ce → typeOf Γ e = some t →
      eval st e = some v → v.ty = t ∧ ceval (cTyEnv Γ) cst ce = some (tyC t, (v.toNat : Int)) := by
  intro e
  induction e with
  | var x =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.some.injEq] at hc; subst hc
    simp only [eval] at hv
    rcases hR.locals x v hv with ⟨hΓ, henv⟩ | ⟨w, rfl, hΓ, -⟩
    · simp only [typeOf, hΓ] at ht; obtain ⟨rfl, -⟩ := (nonVec_eq _ _).1 ht
      simp [ceval, cTyEnv, hΓ, kindC, henv, valC]
    · simp [typeOf, hΓ] at ht
  | lit w =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.some.injEq] at hc; subst hc
    simp only [typeOf] at ht; obtain ⟨rfl, hs⟩ := (nonVec_eq _ _).1 ht
    simp only [eval, Option.some.injEq] at hv; subst hv
    simp [ceval, tyC_inRange w.ty w rfl hs]
  | un op e ih =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce0, hce0, hc⟩ := hc
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨t0, ht0, ht⟩ := ht
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨v0, hv0, hv⟩ := hv
    obtain ⟨hty0, hce⟩ := ih ce0 t0 v0 hce0 ht0 hv0
    rw [ht0] at hc
    cases op
    case bitop b =>
      cases t0 with
      | int t1 =>
        cases t1 <;> simp [unTy] at ht hc; subst ht hc
        rcases v0 with _ | _ | _ | x | _ | _ <;> simp [Val.ty] at hty0
        simp only [evalUn, Option.map_eq_some_iff] at hv
        obtain ⟨r, hr, rfl⟩ := hv
        refine ⟨rfl, ?_⟩
        simp only [ceval, hce, Option.bind_eq_bind, Option.bind_some, Val.toNat_u64]
        rw [ofNat_toBits64, hr]; rfl
      | _ => simp [unTy] at ht
    all_goals (cases t0 <;> simp [unTy] at ht hc <;> subst ht hc)
    · rename_i t0
      exact un_sim t0 .bnot .bnot (Or.inl ⟨rfl, rfl⟩) v0 v hty0 hv hce
    · rename_i t0
      exact un_sim t0 .neg .neg (Or.inr ⟨rfl, rfl⟩) v0 v hty0 hv hce
    · rcases v0 with x | x | x | x | b | x <;> simp [Val.ty] at hty0
      simp [evalUn] at hv; subst hv
      exact ⟨rfl, lnot_sim b hce⟩
  | bin op a b iha ihb =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ca, hca, cb, hcb, hc⟩ := hc
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨ta, hta, tb, htb, ht⟩ := ht
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, hv⟩ := hv
    obtain ⟨htya, hcea⟩ := iha ca ta va hca hta hva
    obtain ⟨htyb, hceb⟩ := ihb cb tb vb hcb htb hvb
    rw [hta] at hc
    cases ta <;> cases tb <;> simp [binTy] at ht
    · rename_i t1 t2
      obtain ⟨rfl, ht⟩ := ht
      cases hcmp : op.isCmp <;> simp [hcmp] at ht hc <;> subst ht hc
      · exact arith_sim t1 op va vb v htya htyb hcmp hv hcea hceb
      · exact cmp_sim t1 op va vb v htya htyb hcmp hv hcea hceb
    · simp at hc; subst hc
      have hop : op = .band ∨ op = .bor ∨ op = .bxor ∨ op = .eq ∨ op = .ne := by
        cases op <;> simp at ht ⊢
      have ht' : t = .bool := by rcases hop with h | h | h | h | h <;> subst h <;> simpa using ht.symm
      subst ht'
      exact bool_sim op va vb v htya htyb hv hcea hceb
  | cast t e ih =>
    intro ce t' v hc ht hv
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce0, hce0, hc⟩ := hc
    simp only [typeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨t0, ht0, ht⟩ := ht
    simp at ht; subst ht
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨v0, hv0, hv⟩ := hv
    simp at hv; subst hv
    obtain ⟨hty0, hce⟩ := ih ce0 t0 v0 hce0 ht0 hv0
    rw [ht0] at hc
    refine ⟨by simp [evalCast], ?_⟩
    by_cases h : t0 = .int t
    · simp [h] at hc; subst hc; subst h
      rw [hce, evalCast_toNat_of_ty t v0 hty0]
    · simp [h] at hc; subst hc
      have hw := cty_width t
      simp only [ceval, hce, convert, cty_unsigned, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
        Option.bind_some, evalCast, Val.toNat_ofNat, tyC, hw]
      simp
  | load a i ih =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ci, hci, hc⟩ := hc
    simp at hc; subst hc
    simp only [typeOf] at ht
    split at ht
    · rename_i elt m hΓ
      split at ht
      · rename_i hti
        simp at ht; subst ht
        obtain ⟨buf, cb, hbuf, helt, hpa, hmem, hcelt, hsize, hdata, hty⟩ := hR.arrs a elt m hΓ
        simp only [eval, hbuf, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hv
        obtain ⟨iv0, hiv, hv⟩ := hv
        rcases iv0 with _ | _ | _ | iv | _ <;> simp only at hv <;> try (simp at hv; done)
        obtain ⟨_, hci'⟩ := ih ci _ _ hci hti hiv
        split at hv
        · rename_i hlt
          have hd := hdata iv.toNat hlt
          rw [hv] at hd
          refine ⟨hty _ _ hlt hv, ?_⟩
          have hlt' : ((iv.toNat : Nat) : Int) < (cb.size : Int) := by rw [hsize]; exact_mod_cast hlt
          simp [ceval, cTyEnv, hΓ, kindC, hpa, hci', hmem, hcelt, hlt', hd, tyC]
        · simp at hv
      · simp at ht
    · simp at ht
  | select c a b ihc iha ihb =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨cc, hcc, ca, hca, cb, hcb, hc⟩ := hc
    simp only [typeOf] at ht
    split at ht
    · rename_i htc
      split at ht
      · rename_i ta hta
        split at ht
        · rename_i htb
          simp at ht; subst ht
          simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨cv0, hcv, hv⟩ := hv
          rcases cv0 with _ | _ | _ | _ | cv <;> simp only at hv <;> try (simp at hv; done)
          · simp only [Option.bind_eq_some_iff] at hv
            obtain ⟨va, hva, vb, hvb, hv⟩ := hv
            simp at hv; subst hv
            obtain ⟨_, hcc'⟩ := ihc cc _ _ hcc htc hcv
            obtain ⟨htya, hca'⟩ := iha ca _ _ hca hta hva
            obtain ⟨htyb, hcb'⟩ := ihb cb _ _ hcb htb hvb
            have hs := typeOf_ne_v256 Γ a _ hta
            have hcta := compileExpr_ctype Γ a ca _ hca hta
            have hctb := compileExpr_ctype Γ b cb _ hcb htb
            rw [hta] at hc
            have hsel : ceval (cTyEnv Γ) cst (.cond cc ca cb) =
                some (CIntTy.usualArith (tyC ta).promote (tyC ta).promote,
                  ((if cv then va else vb).toNat : Int)) := by
              cases cv
              · simp [ceval, hcc', hcta, hctb, hcb', select_conv ta vb htyb hs]
              · simp [ceval, hcc', hcta, hctb, hca', select_conv ta va htya hs]
            have hty' : (if cv then va else vb).ty = ta := by cases cv <;> simp [htya, htyb]
            refine ⟨hty', ?_⟩
            have hr := tyC_inRange ta _ hty' hs
            cases ta with
            | int t =>
              cases t <;> simp [IntTy.wide] at hc <;> subst hc
              · rw [ceval_cast_eq, hsel]
                simp [tyC, cty, CIntTy.promote, CIntTy.rank, usualArith_self, convert, CIntTy.signed,
                  CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max] at hr ⊢
                rw [Int.emod_eq_of_lt] <;> omega
              · rw [ceval_cast_eq, hsel]
                simp [tyC, cty, CIntTy.promote, CIntTy.rank, usualArith_self, convert, CIntTy.signed,
                  CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max] at hr ⊢
                rw [Int.emod_eq_of_lt] <;> omega
              · rw [hsel]; simp [tyC, cty, CIntTy.promote, CIntTy.rank, usualArith_self]
              · rw [hsel]; simp [tyC, cty, CIntTy.promote, CIntTy.rank, usualArith_self]
            | bool =>
              simp at hc; subst hc
              rw [ceval_cast_eq, hsel]
              simp [tyC, CIntTy.promote, CIntTy.rank, usualArith_self, convert,
                  CIntTy.signed, CIntTy.width, CIntTy.inRange, CIntTy.min, CIntTy.max] at hr ⊢
              rw [Int.emod_eq_of_lt] <;> omega
            | v256 => exact absurd rfl hs
        · simp at ht
      · simp at ht
    · simp at ht
  | vred op x =>
    intro ce t v hc ht hv
    simp only [compileExpr, Option.some.injEq] at hc; subst hc
    simp only [typeOf] at ht
    split at ht
    · rename_i hΓ
      simp at ht; subst ht
      simp only [eval] at hv
      split at hv
      · rename_i w hx
        simp at hv; subst hv
        rcases hR.locals x _ hx with ⟨hΓ', -⟩ | ⟨w', hw, -, henv⟩
        · rw [hΓ] at hΓ'; simp at hΓ'
        · cases hw
          refine ⟨rfl, ?_⟩
          simp [ceval, cTyEnv, hΓ, kindC, henv, tyC, cty]
      · simp at hv
    · simp at ht

end LeanHPC.Compiler
