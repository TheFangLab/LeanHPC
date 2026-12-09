/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Syntactic frame rules for the Core IR

A statement that never assigns a local `x` (nor uses it as a loop index)
leaves `x` unchanged; a statement that never stores to an array `a` leaves
`a` unchanged.
-/
import LeanHPC.IR.Logic

namespace LeanHPC.IR

/-- Does the statement assign (or loop over) local `x`? -/
def Stmt.writesLocal (x : String) : Stmt → Bool
  | .skip => false
  | .assign y _ => y == x
  | .store _ _ _ => false
  | .seq s₁ s₂ => s₁.writesLocal x || s₂.writesLocal x
  | .ite _ s₁ s₂ => s₁.writesLocal x || s₂.writesLocal x
  | .loop i _ _ body => i == x || body.writesLocal x
  | .vassign y _ => y == x
  | .vstore _ _ _ => false
  | .loopCond i _ _ _ body => i == x || body.writesLocal x

/-- Does the statement store to array `a`? -/
def Stmt.writesArr (a : String) : Stmt → Bool
  | .skip => false
  | .assign _ _ => false
  | .store b _ _ => b == a
  | .seq s₁ s₂ => s₁.writesArr a || s₂.writesArr a
  | .ite _ s₁ s₂ => s₁.writesArr a || s₂.writesArr a
  | .loop _ _ _ body => body.writesArr a
  | .vassign _ _ => false
  | .vstore b _ _ => b == a
  | .loopCond _ _ _ _ body => body.writesArr a

theorem execLoop_frame {body : State → Option State} {i : String} (P : State → State → Prop)
    (htrans : ∀ s₁ s₂ s₃, P s₁ s₂ → P s₂ s₃ → P s₁ s₃)
    (hset : ∀ s k, P s (s.setLocal i (.u64 k))) (hbody : ∀ s s', body s = some s' → P s s') :
    ∀ k n st st', execLoop body i k n st = some st' → P st st' := by
  intro k n
  induction n generalizing k with
  | zero => intro st st' h; simp only [execLoop, Option.some.injEq] at h; subst h; exact hset _ _
  | succ n ih =>
    intro st st' h
    simp only [execLoop] at h
    cases hb : body (st.setLocal i (.u64 k)) with
    | none => simp [hb] at h
    | some s1 =>
      simp only [hb] at h
      exact htrans _ _ _ (hset st k) (htrans _ _ _ (hbody _ _ hb) (ih _ _ _ h))

theorem execLoopCond_frame {body : State → Option State} {cond : State → Option Val} {i : String}
    (P : State → State → Prop)
    (htrans : ∀ s₁ s₂ s₃, P s₁ s₂ → P s₂ s₃ → P s₁ s₃)
    (hset : ∀ s k, P s (s.setLocal i (.u64 k))) (hbody : ∀ s s', body s = some s' → P s s') :
    ∀ k n st st', execLoopCond body cond i k n st = some st' → P st st' := by
  intro k n
  induction n generalizing k with
  | zero => intro st st' h; simp only [execLoopCond, Option.some.injEq] at h; subst h; exact hset _ _
  | succ n ih =>
    intro st st' h
    simp only [execLoopCond] at h
    split at h
    · cases hb : body (st.setLocal i (.u64 k)) with
      | none => simp [hb] at h
      | some s1 =>
        simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
        exact htrans _ _ _ (hset st k) (htrans _ _ _ (hbody _ _ hb) (ih _ _ _ h))
    · simp only [Option.some.injEq] at h; subst h; exact hset _ _
    · simp at h

theorem exec_assign_inv {st st' : State} {x : String} {e : Expr} (h : exec (.assign x e) st = some st') :
    ∃ v, st' = st.setLocal x v := by
  cases he : eval st e with
  | none => simp [exec, he] at h
  | some v => simp [exec, he] at h; exact ⟨v, h.symm⟩

theorem exec_seq_inv {st st' : State} {s₁ s₂ : Stmt} (h : exec (.seq s₁ s₂) st = some st') :
    ∃ s1, exec s₁ st = some s1 ∧ exec s₂ s1 = some st' := by
  cases h1 : exec s₁ st with
  | none => simp [exec, h1] at h
  | some s1 => simp [exec, h1] at h; exact ⟨s1, rfl, h⟩

theorem exec_locals_frame (x : String) : ∀ (s : Stmt) (st st' : State), s.writesLocal x = false →
    exec s st = some st' → st'.locals x = st.locals x
  | .skip, st, st', _, h => by simp only [exec_skip, Option.some.injEq] at h; subst h; rfl
  | .assign y e, st, st', hw, h => by
    simp only [Stmt.writesLocal, beq_eq_false_iff_ne, ne_eq] at hw
    obtain ⟨v, rfl⟩ := exec_assign_inv h
    simp [Ne.symm hw]
  | .store a i e, st, st', _, h => by
    obtain ⟨buf, iv, v, -, -, -, -, -, rfl⟩ := exec_store_iff.1 h
    rfl
  | .seq s₁ s₂, st, st', hw, h => by
    simp only [Stmt.writesLocal, Bool.or_eq_false_iff] at hw
    obtain ⟨s1, h1, h2⟩ := exec_seq_inv h
    rw [exec_locals_frame x s₂ s1 st' hw.2 h2, exec_locals_frame x s₁ st s1 hw.1 h1]
  | .ite c s₁ s₂, st, st', hw, h => by
    simp only [Stmt.writesLocal, Bool.or_eq_false_iff] at hw
    obtain ⟨b, -, h⟩ := exec_ite_iff.1 h
    cases b
    · exact exec_locals_frame x s₂ st st' hw.2 h
    · exact exec_locals_frame x s₁ st st' hw.1 h
  | .loop i lo hi body, st, st', hw, h => by
    simp only [Stmt.writesLocal, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hw
    obtain ⟨l, hv, -, -, h⟩ := exec_loop_iff.1 h
    exact execLoop_frame (fun s s' => s'.locals x = s.locals x)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun s k => by simp [Ne.symm hw.1])
      (fun s s' hb => exec_locals_frame x body s s' hw.2 hb) _ _ _ _ h
  | .vassign y e, st, st', hw, h => by
    simp only [Stmt.writesLocal, beq_eq_false_iff_ne, ne_eq] at hw
    obtain ⟨w, -, rfl⟩ := exec_vassign_iff.1 h
    simp [Ne.symm hw]
  | .vstore a i e, st, st', _, h => by
    obtain ⟨buf, iv, w, -, -, -, -, rfl⟩ := exec_vstore_iff.1 h
    rfl
  | .loopCond i lo hi c body, st, st', hw, h => by
    simp only [Stmt.writesLocal, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hw
    obtain ⟨l, hv, -, -, h⟩ := exec_loopCond_iff.1 h
    exact execLoopCond_frame (fun s s' => s'.locals x = s.locals x)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun s k => by simp [Ne.symm hw.1])
      (fun s s' hb => exec_locals_frame x body s s' hw.2 hb) _ _ _ _ h

theorem exec_arrs_frame (a : String) : ∀ (s : Stmt) (st st' : State), s.writesArr a = false →
    exec s st = some st' → st'.arrs a = st.arrs a
  | .skip, st, st', _, h => by simp only [exec_skip, Option.some.injEq] at h; subst h; rfl
  | .assign y e, st, st', _, h => by
    obtain ⟨v, rfl⟩ := exec_assign_inv h
    rfl
  | .store b i e, st, st', hw, h => by
    simp only [Stmt.writesArr, beq_eq_false_iff_ne, ne_eq] at hw
    obtain ⟨buf, iv, v, -, -, -, -, -, rfl⟩ := exec_store_iff.1 h
    simp [Ne.symm hw]
  | .seq s₁ s₂, st, st', hw, h => by
    simp only [Stmt.writesArr, Bool.or_eq_false_iff] at hw
    obtain ⟨s1, h1, h2⟩ := exec_seq_inv h
    rw [exec_arrs_frame a s₂ s1 st' hw.2 h2, exec_arrs_frame a s₁ st s1 hw.1 h1]
  | .ite c s₁ s₂, st, st', hw, h => by
    simp only [Stmt.writesArr, Bool.or_eq_false_iff] at hw
    obtain ⟨b, -, h⟩ := exec_ite_iff.1 h
    cases b
    · exact exec_arrs_frame a s₂ st st' hw.2 h
    · exact exec_arrs_frame a s₁ st st' hw.1 h
  | .loop i lo hi body, st, st', hw, h => by
    simp only [Stmt.writesArr] at hw
    obtain ⟨l, hv, -, -, h⟩ := exec_loop_iff.1 h
    exact execLoop_frame (fun s s' => s'.arrs a = s.arrs a)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun s k => rfl)
      (fun s s' hb => exec_arrs_frame a body s s' hw hb) _ _ _ _ h
  | .vassign y e, st, st', _, h => by
    obtain ⟨w, -, rfl⟩ := exec_vassign_iff.1 h
    rfl
  | .vstore b i e, st, st', hw, h => by
    simp only [Stmt.writesArr, beq_eq_false_iff_ne, ne_eq] at hw
    obtain ⟨buf, iv, w, -, -, -, -, rfl⟩ := exec_vstore_iff.1 h
    simp [Ne.symm hw]
  | .loopCond i lo hi c body, st, st', hw, h => by
    simp only [Stmt.writesArr] at hw
    obtain ⟨l, hv, -, -, h⟩ := exec_loopCond_iff.1 h
    exact execLoopCond_frame (fun s s' => s'.arrs a = s.arrs a)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun s k => rfl)
      (fun s s' hb => exec_arrs_frame a body s s' hw hb) _ _ _ _ h

end LeanHPC.IR
