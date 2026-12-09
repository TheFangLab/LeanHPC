/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Inversion lemmas for the IR semantics

Flat characterisations of successful evaluation/execution of each construct;
they make proofs about IR programs independent of how `eval`/`exec` are
written with `Option`'s monadic bind.
-/
import LeanHPC.IR.Semantics

namespace LeanHPC.IR

theorem eval_load_iff {st : State} {a : String} {i : Expr} {v : Val} :
    eval st (.load a i) = some v ↔
      ∃ buf iv, st.arrs a = some buf ∧ eval st i = some (.u64 iv) ∧ iv.toNat < buf.size ∧
        buf.data iv.toNat = some v := by
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨buf, hb, iv0, hi, h⟩
    split at h
    · rename_i iv
      split at h
      · exact ⟨buf, iv, hb, hi, by assumption, h⟩
      · simp at h
    · simp at h
  · rintro ⟨buf, iv, hb, hi, hlt, hd⟩
    exact ⟨buf, hb, .u64 iv, hi, by simp [hlt, hd]⟩

theorem eval_select_iff {st : State} {c a b : Expr} {v : Val} :
    eval st (.select c a b) = some v ↔
      ∃ cv va vb, eval st c = some (.bool cv) ∧ eval st a = some va ∧ eval st b = some vb ∧
        v = (if cv then va else vb) := by
  constructor
  · intro h
    cases hc : eval st c with
    | none => simp [eval, hc] at h
    | some cv0 =>
      cases ha : eval st a with
      | none => cases cv0 <;> simp [eval, hc, ha] at h
      | some va =>
        cases hb : eval st b with
        | none => cases cv0 <;> simp [eval, hc, ha, hb] at h
        | some vb =>
          cases cv0 <;> simp [eval, hc, ha, hb] at h
          rename_i cv
          exact ⟨cv, va, vb, rfl, rfl, rfl, h.symm⟩
  · rintro ⟨cv, va, vb, hc, ha, hb, rfl⟩
    simp [eval, hc, ha, hb]

theorem exec_store_iff {st st' : State} {a : String} {i e : Expr} :
    exec (.store a i e) st = some st' ↔
      ∃ buf iv v, st.arrs a = some buf ∧ eval st i = some (.u64 iv) ∧ eval st e = some v ∧
        iv.toNat < buf.size ∧ v.ty = .int buf.elt ∧ st' = st.setArr a (buf.write iv.toNat v) := by
  constructor
  · intro h
    cases hb : st.arrs a with
    | none => simp [exec, hb] at h
    | some buf =>
      cases hi : eval st i with
      | none => simp [exec, hb, hi] at h
      | some iv0 =>
        cases he : eval st e with
        | none => cases iv0 <;> simp [exec, hb, hi, he] at h
        | some v =>
          cases iv0 <;> simp [exec, hb, hi, he] at h
          rename_i iv
          exact ⟨buf, iv, v, rfl, rfl, rfl, h.1.1, h.1.2, h.2.symm⟩
  · rintro ⟨buf, iv, v, hb, hi, hv, hlt, hty, rfl⟩
    simp [exec, hb, hi, hv, hlt, hty]

theorem exec_ite_iff {st st' : State} {c : Expr} {s₁ s₂ : Stmt} :
    exec (.ite c s₁ s₂) st = some st' ↔
      ∃ b, eval st c = some (.bool b) ∧ (if b then exec s₁ st else exec s₂ st) = some st' := by
  constructor
  · intro h
    cases hc : eval st c with
    | none => simp [exec, hc] at h
    | some cv0 =>
      cases cv0 <;> simp [exec, hc] at h
      rename_i b
      exact ⟨b, rfl, by cases b <;> simpa using h⟩
  · rintro ⟨b, hc, h⟩
    cases b <;> simpa [exec, hc] using h

theorem exec_loop_iff {st st' : State} {i : String} {lo hi : Expr} {body : Stmt} :
    exec (.loop i lo hi body) st = some st' ↔
      ∃ l h, eval st lo = some (.u64 l) ∧ eval st hi = some (.u64 h) ∧
        execLoop (exec body) i l (h.toNat - l.toNat) st = some st' := by
  constructor
  · intro h
    cases hl : eval st lo with
    | none => simp [exec, hl] at h
    | some l0 =>
      cases hh : eval st hi with
      | none => cases l0 <;> simp [exec, hl, hh] at h
      | some h0 =>
        cases l0 <;> cases h0 <;> simp [exec, hl, hh] at h
        rename_i l hv
        exact ⟨l, hv, rfl, rfl, h⟩
  · rintro ⟨l, h, hl, hh, hx⟩
    simp [exec, hl, hh, hx]

theorem exec_loopCond_iff {st st' : State} {i : String} {lo hi c : Expr} {body : Stmt} :
    exec (.loopCond i lo hi c body) st = some st' ↔
      ∃ l h, eval st lo = some (.u64 l) ∧ eval st hi = some (.u64 h) ∧
        execLoopCond (exec body) (fun s => eval s c) i l (h.toNat - l.toNat) st = some st' := by
  constructor
  · intro h
    cases hl : eval st lo with
    | none => simp [exec, hl] at h
    | some l0 =>
      cases hh : eval st hi with
      | none => cases l0 <;> simp [exec, hl, hh] at h
      | some h0 =>
        cases l0 <;> cases h0 <;> simp [exec, hl, hh] at h
        rename_i l hv
        exact ⟨l, hv, rfl, rfl, h⟩
  · rintro ⟨l, h, hl, hh, hx⟩
    simp [exec, hl, hh, hx]

theorem exec_vassign_iff {st st' : State} {x : String} {e : VExpr} :
    exec (.vassign x e) st = some st' ↔ ∃ w, veval st e = some w ∧ st' = st.setLocal x (.v256 w) := by
  constructor
  · intro h
    cases he : veval st e with
    | none => simp [exec, he] at h
    | some w => simp [exec, he] at h; exact ⟨w, rfl, h.symm⟩
  · rintro ⟨w, hw, rfl⟩
    simp [exec, hw]

theorem exec_vstore_iff {st st' : State} {a : String} {i : Expr} {e : VExpr} :
    exec (.vstore a i e) st = some st' ↔
      ∃ buf iv w, st.arrs a = some buf ∧ eval st i = some (.u64 iv) ∧ veval st e = some w ∧
        iv.toNat + buf.vlen ≤ buf.size ∧ st' = st.setArr a (buf.vwrite iv.toNat w) := by
  constructor
  · intro h
    cases hb : st.arrs a with
    | none => simp [exec, hb] at h
    | some buf =>
      cases hi : eval st i with
      | none => simp [exec, hb, hi] at h
      | some iv0 =>
        cases iv0 <;> simp [exec, hb, hi] at h
        rename_i iv
        cases he : veval st e with
        | none => simp [he] at h
        | some w =>
          simp only [he, Option.bind_some] at h
          split at h
          · simp at h; exact ⟨buf, iv, w, rfl, rfl, rfl, by assumption, h.symm⟩
          · simp at h
  · rintro ⟨buf, iv, w, hb, hi, he, hlt, rfl⟩
    simp [exec, hb, hi, he, hlt]

end LeanHPC.IR
