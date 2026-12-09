/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of statement compilation

`compileStmt_correct`: if a well-formed IR statement executes from `st` to
`st'`, then its compiled C statement has a MiniC derivation from any related C
state to a C state related to `st'`.  Since MiniC is deterministic
(`CExec.det`) and stuck on undefined behaviour, this means the C code computes
the same result as the IR and performs no undefined behaviour.

The key step is the counted loop: the C `for` loop re-evaluates its bound at
every iteration; the loop discipline of `checkStmt` ensures this always yields
the value that the IR evaluated once.
-/
import LeanHPC.Compiler.VecCorrect

set_option linter.unusedSimpArgs false

namespace LeanHPC.Compiler

open IR C

/-! ## Frame properties of the IR -/

theorem execLoop_locals {body : IR.State → Option IR.State} {i x : String}
    (hbody : ∀ st st', body st = some st' → st'.locals x = st.locals x) (hx : x ≠ i) :
    ∀ n k st st', execLoop body i k n st = some st' → st'.locals x = st.locals x := by
  intro n
  induction n with
  | zero =>
    intro k st st' h
    simp [execLoop] at h; subst h; simp [hx]
  | succ n ih =>
    intro k st st' h
    simp only [execLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    rw [ih _ _ _ h2, hbody _ _ h1]; simp [hx]

theorem execLoopCond_locals {body : IR.State → Option IR.State} {cond : IR.State → Option Val}
    {i x : String}
    (hbody : ∀ st st', body st = some st' → st'.locals x = st.locals x) (hx : x ≠ i) :
    ∀ n k st st', execLoopCond body cond i k n st = some st' → st'.locals x = st.locals x := by
  intro n
  induction n with
  | zero => intro k st st' h; simp [execLoopCond] at h; subst h; simp [hx]
  | succ n ih =>
    intro k st st' h
    simp only [execLoopCond] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨st1, h1, h2⟩ := h
      rw [ih _ _ _ h2, hbody _ _ h1]; simp [hx]
    · simp at h; subst h; simp [hx]
    · simp at h

/-- Executing a statement does not change locals it does not assign. -/
theorem exec_locals_preserved :
    ∀ (s : Stmt) (st st' : IR.State) (x : String), exec s st = some st' → x ∉ s.assigned →
      st'.locals x = st.locals x := by
  intro s
  induction s with
  | skip => intro st st' x h _; simp [exec] at h; subst h; rfl
  | assign y e =>
    intro st st' x h hx
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    simp at h; subst h
    simp [Stmt.assigned] at hx; simp [hx]
  | store a i e =>
    intro st st' x h _
    obtain ⟨buf, iv, v, _, _, _, _, _, rfl⟩ := exec_store_iff.mp h
    rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    intro st st' x h hx
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    simp [Stmt.assigned] at hx
    rw [ih₂ _ _ _ h2 hx.2, ih₁ _ _ _ h1 hx.1]
  | ite c s₁ s₂ ih₁ ih₂ =>
    intro st st' x h hx
    obtain ⟨b, _, h⟩ := exec_ite_iff.mp h
    simp [Stmt.assigned] at hx
    cases b
    · exact ih₂ _ _ _ (by simpa using h) hx.2
    · exact ih₁ _ _ _ (by simpa using h) hx.1
  | loop i lo hi body ih =>
    intro st st' x h hx
    obtain ⟨l, hh, _, _, h⟩ := exec_loop_iff.mp h
    simp [Stmt.assigned] at hx
    exact execLoop_locals (fun st st' hb => ih st st' x hb hx.2) hx.1 _ _ _ _ h
  | vassign y e =>
    intro st st' x h hx
    obtain ⟨w, -, rfl⟩ := exec_vassign_iff.1 h
    simp [Stmt.assigned] at hx; simp [hx]
  | vstore a i e =>
    intro st st' x h _
    obtain ⟨buf, iv, w, -, -, -, -, rfl⟩ := exec_vstore_iff.1 h
    rfl
  | loopCond i lo hi c body ih =>
    intro st st' x h hx
    obtain ⟨l, hh, _, _, h⟩ := exec_loopCond_iff.mp h
    simp [Stmt.assigned] at hx
    exact execLoopCond_locals (fun st st' hb => ih st st' x hb hx.2) hx.1 _ _ _ _ h

/-- Load-free expressions only depend on the variables they mention. -/
theorem eval_congr (st st' : IR.State) :
    ∀ (e : Expr), e.hasLoad = false → (∀ x ∈ e.vars, st.locals x = st'.locals x) →
      eval st e = eval st' e := by
  intro e
  induction e with
  | var x => intro _ h; simp [eval, h x (by simp [Expr.vars])]
  | lit v => intro _ _; rfl
  | un op e ih =>
    intro hl h; simp [Expr.hasLoad] at hl
    simp [eval, ih hl (fun x hx => h x (by simpa [Expr.vars] using hx))]
  | bin op a b iha ihb =>
    intro hl h; simp [Expr.hasLoad] at hl
    simp [eval, iha hl.1 (fun x hx => h x (by simp [Expr.vars, hx])),
      ihb hl.2 (fun x hx => h x (by simp [Expr.vars, hx]))]
  | cast t e ih =>
    intro hl h; simp [Expr.hasLoad] at hl
    simp [eval, ih hl (fun x hx => h x (by simpa [Expr.vars] using hx))]
  | load a i _ => intro hl _; simp [Expr.hasLoad] at hl
  | select c a b ihc iha ihb =>
    intro hl h; simp [Expr.hasLoad] at hl
    simp [eval, ihc hl.1.1 (fun x hx => h x (by simp [Expr.vars, hx])),
      iha hl.1.2 (fun x hx => h x (by simp [Expr.vars, hx])),
      ihb hl.2 (fun x hx => h x (by simp [Expr.vars, hx]))]
  | vred op x => intro _ h; simp [eval, h x (by simp [Expr.vars])]

/-! ## Preservation of the simulation relation -/

theorem Rel.env_of_scalar {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) {x : String} {v : Val} (hx : st.locals x = some v) (hv : v.ty ≠ .v256) :
    Γ x = some (.scalar v.ty) ∧ cst.env x = some (valC v) := by
  rcases hR.locals x v hx with h | ⟨w, rfl, -⟩
  · exact h
  · simp [Val.ty] at hv

theorem Rel.setLocal {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) (x : String) (v : Val) (hx : Γ x = some (.scalar v.ty)) :
    Rel Γ blk (st.setLocal x v) (cst.setVar x (valC v)) where
  locals := by
    intro y w hy
    by_cases h : y = x
    · subst h; simp at hy; subst hy; exact Or.inl ⟨hx, by simp [CState.setVar]⟩
    · simp [h] at hy
      rcases hR.locals y w hy with ⟨h1, h2⟩ | ⟨w', hw, h1, h2⟩
      · exact Or.inl ⟨h1, by simp [CState.setVar, h, h2]⟩
      · exact Or.inr ⟨w', hw, h1, by simp [CState.setVar, h, h2]⟩
  arrs := by
    intro a elt m ha
    obtain ⟨buf, cb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR.arrs a elt m ha
    have hne : a ≠ x := by intro h; subst h; rw [hx] at ha; cases ha
    exact ⟨buf, cb, by simpa using h1, h2, by simp [CState.setVar, hne, h3], h4, h5, h6, h7, h8⟩
  inj := hR.inj

theorem Rel.store {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) (a : String) (elt : IntTy) (m : Bool) (ha : Γ a = some (.array elt m))
    (buf : Buf) (hbuf : st.arrs a = some buf) (cb : CBlock) (hcb : cst.mem (blk a) = some cb)
    (i : Nat) (v : Val) (hv : v.ty = .int buf.elt) :
    Rel Γ blk (st.setArr a (buf.write i v)) (cst.setBlock (blk a) (cb.write i v.toNat)) where
  locals := by
    intro y w hy
    rcases hR.locals y w hy with ⟨h1, h2⟩ | ⟨w', hw, h1, h2⟩
    · exact Or.inl ⟨h1, by simpa [CState.setBlock] using h2⟩
    · exact Or.inr ⟨w', hw, h1, by simpa [CState.setBlock] using h2⟩
  arrs := by
    intro a' elt' m' ha'
    obtain ⟨buf', cb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR.arrs a' elt' m' ha'
    by_cases h : a' = a
    · subst h
      rw [hbuf] at h1; cases h1; rw [hcb] at h4; cases h4
      refine ⟨buf.write i v, cb.write i v.toNat, by simp, by simpa using h2, by simpa [CState.setBlock] using h3,
        by simp [CState.setBlock], by simpa [CBlock.write] using h5, by simpa [CBlock.write] using h6, ?_, ?_⟩
      · intro j hj
        simp at hj
        by_cases hji : j = i
        · subst hji; simp [CBlock.write]
        · simp [CBlock.write, hji, h7 j hj]
      · intro j w hj hw
        simp at hj hw
        by_cases hji : j = i
        · subst hji; simp at hw; subst hw; rw [hv, h2]
        · simp [hji] at hw; exact h8 j w hj hw
    · have hne : blk a' ≠ blk a := fun hb => h (hR.inj _ _ _ _ _ _ ha' ha hb)
      exact ⟨buf', cb', by simp [h, h1], h2, by simpa [CState.setBlock] using h3,
        by simp [CState.setBlock, hne, h4], h5, h6, h7, h8⟩
  inj := hR.inj

/-! ## Loop condition -/

theorem ceval_lt_u64 {Γ : CTyEnv} {cst : CState} {ca cb : CExpr} (k h : BitVec 64)
    (ha : ceval Γ cst ca = some (.ulong, (k.toNat : Int)))
    (hb : ceval Γ cst cb = some (.ulong, (h.toNat : Int))) :
    ceval Γ cst (.binop .lt ca cb) = some (.int, if k.toNat < h.toNat then 1 else 0) := by
  have hk := k.isLt; have hh := h.isLt
  simp [ceval, ha, hb, CBinOp.isShift, CBinOp.isCmp, CIntTy.promote, CIntTy.rank, usualArith_self,
    convert, CIntTy.signed, CIntTy.width, cmpOp]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  by_cases hlt : k.toNat < h.toNat <;> simp [hlt] <;> omega

/-! ## Statements -/

theorem contains_false {l : List String} {x : String} (h : (l.contains x) = false) : x ∉ l := by
  simpa using h

theorem compileStmt_correct {Γ : TyEnv} {blk : String → Nat} :
    ∀ (s : Stmt) (cs : CStmt) (st st' : IR.State) (cst : CState),
      checkStmt Γ s = true → compileStmt Γ s = some cs → Rel Γ blk st cst → exec s st = some st' →
      ∃ cst', CExec (cTyEnv Γ) cs cst cst' ∧ Rel Γ blk st' cst' := by
  intro s
  induction s with
  | skip =>
    intro cs st st' cst _ hc hR h
    simp [compileStmt] at hc; subst hc
    simp [exec] at h; subst h
    exact ⟨cst, .skip _, hR⟩
  | assign x e =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce, hce, hc⟩ := hc
    simp at hc; subst hc
    simp only [checkStmt] at hck
    split at hck
    · rename_i t hΓ
      simp at hck
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, h⟩ := h
      simp at h; subst h
      obtain ⟨hty, hce'⟩ := compileExpr_correct hR e ce t v hce hck hv
      subst hty
      refine ⟨cst.setVar x (valC v), ?_, hR.setLocal x v hΓ⟩
      exact .assign _ _ _ (tyC v.ty) _ _ _ (by simp [cTyEnv, hΓ, kindC]) hce' (convert_tyC _ v rfl (typeOf_ne_v256 Γ e _ hck))
    · simp at hck
  | store a i e =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ci, hci, ce, hce, hc⟩ := hc
    simp at hc; subst hc
    simp only [checkStmt] at hck
    split at hck
    · rename_i elt hΓ
      simp at hck
      obtain ⟨hti, hte⟩ := hck
      obtain ⟨buf, cb, hbuf, helt, hpa, hmem, hcelt, hsize, _, _⟩ := hR.arrs a elt true hΓ
      obtain ⟨buf', iv, v, hbuf', hiv, hv, hlt, htyv0, h⟩ := exec_store_iff.mp h
      rw [hbuf] at hbuf'; cases hbuf'; subst h
      have hcond : iv.toNat < buf.size ∧ v.ty = .int buf.elt := ⟨hlt, htyv0⟩
      · obtain ⟨_, hci'⟩ := compileExpr_correct hR i ci _ _ hci hti hiv
        obtain ⟨htyv, hce'⟩ := compileExpr_correct hR e ce _ _ hce hte hv
        refine ⟨cst.setBlock (blk a) (cb.write iv.toNat v.toNat), ?_,
          hR.store a elt true hΓ buf hbuf cb hmem iv.toNat v hcond.2⟩
        have hconv := convert_tyC (.int elt) v htyv (by simp)
        have hst := CExec.store (Γ := cTyEnv Γ) cst a ci ce (cty elt) (blk a) 0 _ _ _ _ _ cb
          (by simp [cTyEnv, hΓ, kindC]) hpa hci' hce' hmem hcelt (by simp)
          (by rw [hsize]; simp; exact_mod_cast hcond.1) hconv
        simpa using hst
    · simp at hck
  | seq s₁ s₂ ih₁ ih₂ =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := hc
    simp at hc; subst hc
    simp [checkStmt] at hck
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    obtain ⟨cst1, hx1, hR1⟩ := ih₁ c₁ st st1 cst hck.1 hc₁ hR h1
    obtain ⟨cst2, hx2, hR2⟩ := ih₂ c₂ st1 st' cst1 hck.2 hc₂ hR1 h2
    exact ⟨cst2, .seq _ _ _ _ _ hx1 hx2, hR2⟩
  | ite c s₁ s₂ ih₁ ih₂ =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨cc, hcc, c₁, hc₁, c₂, hc₂, hc⟩ := hc
    simp at hc; subst hc
    simp [checkStmt] at hck
    obtain ⟨⟨htc, hck₁⟩, hck₂⟩ := hck
    obtain ⟨b, hcv, h⟩ := exec_ite_iff.mp h
    obtain ⟨_, hcc'⟩ := compileExpr_correct hR c cc _ _ hcc htc hcv
    cases b
    · obtain ⟨cst', hx, hR'⟩ := ih₂ c₂ st st' cst hck₂ hc₂ hR (by simpa using h)
      exact ⟨cst', .ifFalse _ _ _ _ _ _ (by simpa [tyC] using hcc') hx, hR'⟩
    · obtain ⟨cst', hx, hR'⟩ := ih₁ c₁ st st' cst hck₁ hc₁ hR (by simpa using h)
      exact ⟨cst', .ifTrue _ _ _ _ _ _ 1 (by simpa [tyC] using hcc') (by decide) hx, hR'⟩
  | loop i lo hi body ih =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨clo, hclo, chi, hchi, cbody, hcbody, hc⟩ := hc
    simp at hc; subst hc
    simp only [checkStmt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.all_eq_true] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨hΓi, htlo⟩, hthi⟩, hnoload⟩, hihi⟩, hibody⟩, hfree⟩, hckb⟩ := hck
    have hihi' := contains_false hihi
    have hibody' := contains_false hibody
    have hfree' : ∀ x ∈ hi.vars, x ∉ body.assigned := fun x hx => by
      have := hfree x hx; simp at this; exact this
    obtain ⟨l, hv, hl, hh, h⟩ := exec_loop_iff.mp h
    -- the compiled loop condition and step
    let cond : CExpr := .binop .lt (.var i) chi
    let step : CExpr := .binop .add (.var i) one64
    have hstep_c : compileExpr Γ (.bin .add (.var i) (.lit (.u64 1))) = some step := by
      simp [compileExpr, typeOf, hΓi, compileArith, IntTy.wide, cbinop, step, one64, tyC, cty, Val.ty, nonVec,
        BinOp.isCmp]
    have hstep_t : typeOf Γ (.bin .add (.var i) (.lit (.u64 1))) = some (.int .u64) := by
      simp [typeOf, hΓi, binTy, Val.ty, BinOp.isCmp, nonVec]
    -- main loop invariant, by induction on the remaining iteration count
    have key : ∀ (n : Nat) (k : BitVec 64) (stA : IR.State) (cstA : CState),
        Rel Γ blk (stA.setLocal i (.u64 k)) cstA →
        eval (stA.setLocal i (.u64 k)) hi = some (.u64 hv) →
        k.toNat + n = max hv.toNat k.toNat →
        execLoop (exec body) i k n stA = some st' →
        ∃ cst', CExec (cTyEnv Γ) (.whileLoop cond (.seq cbody (.assign i step))) cstA cst' ∧
          Rel Γ blk st' cst' := by
      intro n
      induction n with
      | zero =>
        intro k stA cstA hRA hhi hn hloop
        simp [execLoop] at hloop; subst hloop
        have hik := (hRA.env_of_scalar (x := i) (v := .u64 k) (by simp) (by simp [Val.ty])).2
        obtain ⟨_, hchi'⟩ := compileExpr_correct hRA hi chi _ _ hchi hthi hhi
        have hc := ceval_lt_u64 (Γ := cTyEnv Γ) (cst := cstA) (ca := .var i) k hv
          (by simp [ceval, cTyEnv, hΓi, kindC, hik, valC, Val.ty, tyC, cty]) (by simpa [tyC, cty] using hchi')
        have hge : ¬ k.toNat < hv.toNat := by omega
        simp [hge] at hc
        exact ⟨cstA, .whileFalse _ _ _ _ hc, hRA⟩
      | succ n ihn =>
        intro k stA cstA hRA hhi hn hloop
        have hlt : k.toNat < hv.toNat := by omega
        simp only [execLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at hloop
        obtain ⟨st1, hb1, hloop⟩ := hloop
        -- condition is true
        have hik := (hRA.env_of_scalar (x := i) (v := .u64 k) (by simp) (by simp [Val.ty])).2
        obtain ⟨_, hchi'⟩ := compileExpr_correct hRA hi chi _ _ hchi hthi hhi
        have hc := ceval_lt_u64 (Γ := cTyEnv Γ) (cst := cstA) (ca := .var i) k hv
          (by simp [ceval, cTyEnv, hΓi, kindC, hik, valC, Val.ty, tyC, cty]) (by simpa [tyC, cty] using hchi')
        simp [hlt] at hc
        -- body
        obtain ⟨cst1, hxb, hR1⟩ := ih cbody _ _ cstA hckb hcbody hRA hb1
        -- step `i = i + 1`
        have hi1 : st1.locals i = some (.u64 k) := by
          rw [exec_locals_preserved body _ _ i hb1 hibody']; simp
        have hstep_e : eval st1 (.bin .add (.var i) (.lit (.u64 1))) = some (.u64 (k + 1)) := by
          simp [eval, hi1, evalBin, binBV, BinOp.isCmp, arithBV]
        obtain ⟨_, hstep'⟩ := compileExpr_correct hR1 _ _ _ _ hstep_c hstep_t hstep_e
        have hR2 := hR1.setLocal i (.u64 (k + 1)) (by simpa [Val.ty] using hΓi)
        have hxs : CExec (cTyEnv Γ) (.assign i step) cst1 (cst1.setVar i (valC (.u64 (k + 1)))) :=
          .assign _ _ _ (tyC (.int .u64)) _ _ _ (by simp [cTyEnv, hΓi, kindC]) hstep'
            (convert_tyC _ (.u64 (k + 1)) rfl (by simp [Val.ty]))
        -- the bound is unchanged
        have hhi1 : eval (st1.setLocal i (.u64 (k + 1))) hi = some (.u64 hv) := by
          rw [← hhi]
          apply eval_congr _ _ hi (by simpa using hnoload)
          intro x hx
          have hxi : x ≠ i := fun h => hihi' (h ▸ hx)
          simp [hxi]
          rw [exec_locals_preserved body _ _ x hb1 (hfree' x hx)]
          simp [hxi]
        have hk1 : (k + 1).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add]; simp; omega
        obtain ⟨cst', hxw, hR'⟩ := ihn (k + 1) st1 _ hR2 hhi1 (by omega) hloop
        exact ⟨cst', .whileTrue _ _ _ _ _ _ 1 hc (by decide) (.seq _ _ _ _ _ hxb hxs) hxw, hR'⟩
    -- initialisation `i = lo`
    obtain ⟨_, hclo'⟩ := compileExpr_correct hR lo clo _ _ hclo htlo hl
    have hR0 := hR.setLocal i (.u64 l) (by simpa [Val.ty] using hΓi)
    have hxi : CExec (cTyEnv Γ) (.assign i clo) cst (cst.setVar i (valC (.u64 l))) :=
      .assign _ _ _ (tyC (.int .u64)) _ _ _ (by simp [cTyEnv, hΓi, kindC]) hclo' (convert_tyC _ (.u64 l) rfl (by simp [Val.ty]))
    have hhi0 : eval (st.setLocal i (.u64 l)) hi = some (.u64 hv) := by
      rw [← hh]
      apply eval_congr _ _ hi (by simpa using hnoload)
      intro x hx
      have hxi : x ≠ i := fun h => hihi' (h ▸ hx)
      simp [hxi]
    obtain ⟨cst', hxw, hR'⟩ := key _ l st _ hR0 hhi0 (by omega) h
    exact ⟨cst', .forLoop _ _ _ _ _ _ _ (.seq _ _ _ _ _ hxi hxw), hR'⟩
  | vassign x e =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce, hce, hc⟩ := hc
    simp at hc; subst hc
    simp only [checkStmt, Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨hΓ, hvc⟩ := hck
    obtain ⟨w, hw, rfl⟩ := exec_vassign_iff.1 h
    exact ⟨_, .vassign _ _ _ _ (by simp [cTyEnv, hΓ, kindC]) (compileVExpr_correct hR e ce w hce hvc hw),
      hR.setVLocal x w hΓ⟩
  | vstore a i e =>
    intro cs st st' cst hck hc hR h
    simp only [checkStmt] at hck
    split at hck
    · rename_i elt hΓ
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      obtain ⟨hti, hvc⟩ := hck
      simp only [compileStmt, hΓ, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨ci, hci, ce, hce, hc⟩ := hc
      simp at hc; subst hc
      obtain ⟨buf, cb, hbuf, helt, hpa, hmem, hcelt, hsize, _, _⟩ := hR.arrs a elt true hΓ
      obtain ⟨buf', iv, w, hbuf', hiv, hw, hlt, h⟩ := exec_vstore_iff.1 h
      rw [hbuf] at hbuf'; cases hbuf'; subst h
      obtain ⟨_, hci'⟩ := compileExpr_correct hR i ci _ _ hci hti hiv
      have hce' := compileVExpr_correct hR e ce w hce hvc hw
      have hv : vlenOf (cty elt) = buf.vlen := by simp [vlenOf, Buf.vlen, helt, cty_width]
      have hst := CExec.vstore (Γ := cTyEnv Γ) cst (cty elt) a ci ce (blk a) 0 _ _ w cb
        (by simp [cTyEnv, hΓ, kindC]) hpa hci' hce' hmem hcelt (by simp)
        (by rw [hsize, hv]; simpa using hlt)
      refine ⟨cst.setBlock (blk a) (cb.vwrite iv.toNat w), by simpa using hst, ?_⟩
      exact hR.vstore a elt true hΓ buf hbuf cb hmem iv.toNat w
    · simp at hck
  | loopCond i lo hi c body ih =>
    intro cs st st' cst hck hc hR h
    simp only [compileStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨clo, hclo, chi, hchi, cc, hcc, cbody, hcbody, hc⟩ := hc
    simp at hc; subst hc
    simp only [checkStmt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.all_eq_true] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hΓi, htlo⟩, hthi⟩, hnoload⟩, hihi⟩, hibody⟩, hfree⟩, htc⟩, hckb⟩ := hck
    have hihi' := contains_false hihi
    have hibody' := contains_false hibody
    have hfree' : ∀ x ∈ hi.vars, x ∉ body.assigned := fun x hx => by
      have := hfree x hx; simp at this; exact this
    obtain ⟨l, hv, hl, hh, h⟩ := exec_loopCond_iff.mp h
    let cond : CExpr := .binop .lt (.var i) chi
    let step : CExpr := .binop .add (.var i) one64
    have hstep_c : compileExpr Γ (.bin .add (.var i) (.lit (.u64 1))) = some step := by
      simp [compileExpr, typeOf, hΓi, compileArith, IntTy.wide, cbinop, step, one64, tyC, cty, Val.ty, nonVec,
        BinOp.isCmp]
    have hstep_t : typeOf Γ (.bin .add (.var i) (.lit (.u64 1))) = some (.int .u64) := by
      simp [typeOf, hΓi, binTy, Val.ty, BinOp.isCmp, nonVec]
    have key : ∀ (n : Nat) (k : BitVec 64) (stA : IR.State) (cstA : CState),
        Rel Γ blk (stA.setLocal i (.u64 k)) cstA →
        eval (stA.setLocal i (.u64 k)) hi = some (.u64 hv) →
        k.toNat + n = max hv.toNat k.toNat →
        execLoopCond (exec body) (fun s => eval s c) i k n stA = some st' →
        ∃ cst', CExec (cTyEnv Γ) (.whileBrk cond cc (.seq cbody (.assign i step))) cstA cst' ∧
          Rel Γ blk st' cst' := by
      intro n
      induction n with
      | zero =>
        intro k stA cstA hRA hhi hn hloop
        simp [execLoopCond] at hloop; subst hloop
        have hik := (hRA.env_of_scalar (x := i) (v := .u64 k) (by simp) (by simp [Val.ty])).2
        obtain ⟨_, hchi'⟩ := compileExpr_correct hRA hi chi _ _ hchi hthi hhi
        have hc := ceval_lt_u64 (Γ := cTyEnv Γ) (cst := cstA) (ca := .var i) k hv
          (by simp [ceval, cTyEnv, hΓi, kindC, hik, valC, Val.ty, tyC, cty]) (by simpa [tyC, cty] using hchi')
        have hge : ¬ k.toNat < hv.toNat := by omega
        simp [hge] at hc
        exact ⟨cstA, .whileBrkFalse _ _ _ _ _ hc, hRA⟩
      | succ n ihn =>
        intro k stA cstA hRA hhi hn hloop
        have hlt : k.toNat < hv.toNat := by omega
        have hik := (hRA.env_of_scalar (x := i) (v := .u64 k) (by simp) (by simp [Val.ty])).2
        obtain ⟨_, hchi'⟩ := compileExpr_correct hRA hi chi _ _ hchi hthi hhi
        have hc := ceval_lt_u64 (Γ := cTyEnv Γ) (cst := cstA) (ca := .var i) k hv
          (by simp [ceval, cTyEnv, hΓi, kindC, hik, valC, Val.ty, tyC, cty]) (by simpa [tyC, cty] using hchi')
        simp [hlt] at hc
        simp only [execLoopCond] at hloop
        rcases hcv : eval (stA.setLocal i (.u64 k)) c with _ | cv
        · simp [hcv] at hloop
        rcases cv with _ | _ | _ | _ | b | _
        all_goals (try (simp [hcv] at hloop; done))
        obtain ⟨_, hcc'⟩ := compileExpr_correct hRA c cc _ _ hcc htc hcv
        cases b
        · -- the early exit: `if (!cond) break;`
          simp [hcv] at hloop; subst hloop
          exact ⟨cstA, .whileBrkBreak _ _ _ _ _ _ 1 hc (by decide) (by simpa [tyC] using hcc'), hRA⟩
        · simp only [hcv, Option.bind_eq_bind, Option.bind_eq_some_iff] at hloop
          obtain ⟨st1, hb1, hloop⟩ := hloop
          obtain ⟨cst1, hxb, hR1⟩ := ih cbody _ _ cstA hckb hcbody hRA hb1
          have hi1 : st1.locals i = some (.u64 k) := by
            rw [exec_locals_preserved body _ _ i hb1 hibody']; simp
          have hstep_e : eval st1 (.bin .add (.var i) (.lit (.u64 1))) = some (.u64 (k + 1)) := by
            simp [eval, hi1, evalBin, binBV, BinOp.isCmp, arithBV]
          obtain ⟨_, hstep'⟩ := compileExpr_correct hR1 _ _ _ _ hstep_c hstep_t hstep_e
          have hR2 := hR1.setLocal i (.u64 (k + 1)) (by simpa [Val.ty] using hΓi)
          have hxs : CExec (cTyEnv Γ) (.assign i step) cst1 (cst1.setVar i (valC (.u64 (k + 1)))) :=
            .assign _ _ _ (tyC (.int .u64)) _ _ _ (by simp [cTyEnv, hΓi, kindC]) hstep'
              (convert_tyC _ (.u64 (k + 1)) rfl (by simp [Val.ty]))
          have hhi1 : eval (st1.setLocal i (.u64 (k + 1))) hi = some (.u64 hv) := by
            rw [← hhi]
            apply eval_congr _ _ hi (by simpa using hnoload)
            intro x hx
            have hxi : x ≠ i := fun h => hihi' (h ▸ hx)
            simp [hxi]
            rw [exec_locals_preserved body _ _ x hb1 (hfree' x hx)]
            simp [hxi]
          have hk1 : (k + 1).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          obtain ⟨cst', hxw, hR'⟩ := ihn (k + 1) st1 _ hR2 hhi1 (by omega) hloop
          exact ⟨cst', .whileBrkTrue _ _ _ _ _ _ _ _ 1 1 hc (by decide) (by simpa [tyC] using hcc')
            (by decide) (.seq _ _ _ _ _ hxb hxs) hxw, hR'⟩
    obtain ⟨_, hclo'⟩ := compileExpr_correct hR lo clo _ _ hclo htlo hl
    have hR0 := hR.setLocal i (.u64 l) (by simpa [Val.ty] using hΓi)
    have hxi : CExec (cTyEnv Γ) (.assign i clo) cst (cst.setVar i (valC (.u64 l))) :=
      .assign _ _ _ (tyC (.int .u64)) _ _ _ (by simp [cTyEnv, hΓi, kindC]) hclo'
        (convert_tyC _ (.u64 l) rfl (by simp [Val.ty]))
    have hhi0 : eval (st.setLocal i (.u64 l)) hi = some (.u64 hv) := by
      rw [← hh]
      apply eval_congr _ _ hi (by simpa using hnoload)
      intro x hx
      have hxi : x ≠ i := fun h => hihi' (h ▸ hx)
      simp [hxi]
    obtain ⟨cst', hxw, hR'⟩ := key _ l st _ hR0 hhi0 (by omega) h
    exact ⟨cst', .forBrk _ _ _ _ _ _ _ _ (.seq _ _ _ _ _ hxi hxw), hR'⟩

end LeanHPC.Compiler
