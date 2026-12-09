/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Program logic for the Core IR

Total-correctness reasoning principles over the functional semantics:
straight-line code is executed symbolically by `simp` (using the `@[simp]`
equations below), and loops are handled by the invariant rule `execLoop_inv`.
Because the semantics is total and `none` means "went wrong", proving
`exec s st = some st'` establishes both termination and absence of runtime
errors (and hence, through the verified compiler, of C undefined behaviour).
-/
import LeanHPC.IR.Inversion

namespace LeanHPC.IR

/-! ## Symbolic execution equations -/

@[simp] theorem exec_skip (st : State) : exec .skip st = some st := rfl

@[simp] theorem exec_seq (s₁ s₂ : Stmt) (st : State) :
    exec (.seq s₁ s₂) st = (exec s₁ st).bind (exec s₂) := rfl

@[simp] theorem exec_assign (x : String) (e : Expr) (st : State) :
    exec (.assign x e) st = (eval st e).map (st.setLocal x) := by
  simp [exec]; cases eval st e <;> rfl

@[simp] theorem eval_var (st : State) (x : String) : eval st (.var x) = st.locals x := rfl
@[simp] theorem eval_lit (st : State) (v : Val) : eval st (.lit v) = some v := rfl

@[simp] theorem eval_bin (st : State) (op : BinOp) (a b : Expr) :
    eval st (.bin op a b) = (eval st a).bind (fun va => (eval st b).bind (evalBin op va)) := rfl

@[simp] theorem eval_un (st : State) (op : UnOp) (e : Expr) :
    eval st (.un op e) = (eval st e).bind (evalUn op) := rfl

@[simp] theorem eval_cast (st : State) (t : IntTy) (e : Expr) :
    eval st (.cast t e) = (eval st e).map (evalCast t) := by
  simp [eval]; cases eval st e <;> rfl

theorem eval_load_of {st : State} {a : String} {i : Expr} {buf : Buf} {iv : BitVec 64} {v : Val}
    (hb : st.arrs a = some buf) (hi : eval st i = some (.u64 iv)) (hlt : iv.toNat < buf.size)
    (hd : buf.data iv.toNat = some v) : eval st (.load a i) = some v :=
  eval_load_iff.mpr ⟨buf, iv, hb, hi, hlt, hd⟩

theorem eval_select_of {st : State} {c a b : Expr} {cv : Bool} {va vb : Val}
    (hc : eval st c = some (.bool cv)) (ha : eval st a = some va) (hb : eval st b = some vb) :
    eval st (.select c a b) = some (if cv then va else vb) :=
  eval_select_iff.mpr ⟨cv, va, vb, hc, ha, hb, rfl⟩

theorem exec_store_of {st : State} {a : String} {i e : Expr} {buf : Buf} {iv : BitVec 64} {v : Val}
    (hb : st.arrs a = some buf) (hi : eval st i = some (.u64 iv)) (he : eval st e = some v)
    (hlt : iv.toNat < buf.size) (hty : v.ty = .int buf.elt) :
    exec (.store a i e) st = some (st.setArr a (buf.write iv.toNat v)) :=
  exec_store_iff.mpr ⟨buf, iv, v, hb, hi, he, hlt, hty, rfl⟩

/-- Unfolding equations used for symbolic execution (the side conditions become
`if`s that `simp` discharges from hypotheses). -/
theorem eval_load_eq (st : State) (a : String) (i : Expr) :
    eval st (.load a i) = (st.arrs a).bind (fun buf => (eval st i).bind (fun iv =>
      match iv with
      | .u64 iv => if iv.toNat < buf.size then buf.data iv.toNat else none
      | _ => none)) := by
  simp only [eval]; rfl

theorem eval_select_eq (st : State) (c a b : Expr) :
    eval st (.select c a b) = (eval st c).bind (fun cv =>
      match cv with
      | .bool cv => (eval st a).bind (fun va => (eval st b).bind (fun vb => some (if cv then va else vb)))
      | _ => none) := by
  simp only [eval]; rfl

theorem exec_store_eq (st : State) (a : String) (i e : Expr) :
    exec (.store a i e) st = (st.arrs a).bind (fun buf => (eval st i).bind (fun iv =>
      match iv with
      | .u64 iv => (eval st e).bind (fun v =>
          if iv.toNat < buf.size ∧ v.ty = .int buf.elt then some (st.setArr a (buf.write iv.toNat v))
          else none)
      | _ => none)) := by
  simp only [exec]; rfl

/-- Push conditionals below value constructors (keeps symbolic values in
constructor form, so that the operator matches reduce). -/
@[simp] theorem ite_u8 (c : Prop) [Decidable c] (x y : BitVec 8) :
    (if c then Val.u8 x else Val.u8 y) = Val.u8 (if c then x else y) := by split <;> rfl
@[simp] theorem ite_u16 (c : Prop) [Decidable c] (x y : BitVec 16) :
    (if c then Val.u16 x else Val.u16 y) = Val.u16 (if c then x else y) := by split <;> rfl
@[simp] theorem ite_u32 (c : Prop) [Decidable c] (x y : BitVec 32) :
    (if c then Val.u32 x else Val.u32 y) = Val.u32 (if c then x else y) := by split <;> rfl
@[simp] theorem ite_u64 (c : Prop) [Decidable c] (x y : BitVec 64) :
    (if c then Val.u64 x else Val.u64 y) = Val.u64 (if c then x else y) := by split <;> rfl
@[simp] theorem ite_bool (c : Prop) [Decidable c] (x y : Bool) :
    (if c then Val.bool x else Val.bool y) = Val.bool (if c then x else y) := by split <;> rfl

/-- Natural numbers below `2^64` embed faithfully into `BitVec 64`. -/
theorem toNat_ofNat64 {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  simp [Nat.mod_eq_of_lt h]

theorem ofNat64_add (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq; simp

@[simp] theorem ofNat64_add_one (x : Nat) : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ite_ofNat64 (c : Prop) [Decidable c] (x y : Nat) :
    (if c then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (if c then x else y) := by
  split <;> rfl

theorem ite_lt_iff' (c : Prop) [Decidable c] (x y n : Nat) :
    ((if c then x else y) < n) = (if c then x < n else y < n) := by
  split <;> rfl

/-- The DSL idiom `sel (x <ᵤ y) x y` computes a minimum. -/
@[simp] theorem ite_lt_min (x y : Nat) : (if x < y then x else y) = min x y := by
  simp only [Nat.min_def]; split <;> split <;> omega

theorem ofNat64_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ## Step-wise execution (keeps intermediate states small) -/

theorem exec_assign_of {st : State} {x : String} {e : Expr} {v : Val} (h : eval st e = some v) :
    exec (.assign x e) st = some (st.setLocal x v) := by
  simp [h]

theorem exec_seq_of {s₁ s₂ : Stmt} {st st₁ : State} (h : exec s₁ st = some st₁) :
    exec (.seq s₁ s₂) st = exec s₂ st₁ := by
  simp [h]

theorem exec_ite_true {st : State} {c : Expr} {s₁ s₂ : Stmt} (h : eval st c = some (.bool true)) :
    exec (.ite c s₁ s₂) st = exec s₁ st := by
  simp [exec, h]

theorem exec_ite_false {st : State} {c : Expr} {s₁ s₂ : Stmt} (h : eval st c = some (.bool false)) :
    exec (.ite c s₁ s₂) st = exec s₂ st := by
  simp [exec, h]

/-! ## Loops -/

/-- Loop invariant rule.  `Inv k st` describes the state before iteration `k`
(counter not yet set); the final state is `st'` with the counter set to its
final value. -/
theorem execLoop_inv {body : State → Option State} {i : String} {Inv : Nat → State → Prop}
    (l : BitVec 64) (n : Nat)
    (hstep : ∀ k st, k < n → Inv k st →
      ∃ st', body (st.setLocal i (.u64 (l + BitVec.ofNat 64 k))) = some st' ∧ Inv (k + 1) st') :
    ∀ st, Inv 0 st → ∃ st', Inv n st' ∧
      execLoop body i l n st = some (st'.setLocal i (.u64 (l + BitVec.ofNat 64 n))) := by
  suffices h : ∀ r k st, k + r = n → Inv k st → ∃ st', Inv n st' ∧
      execLoop body i (l + BitVec.ofNat 64 k) r st = some (st'.setLocal i (.u64 (l + BitVec.ofNat 64 n))) by
    intro st h0
    have := h n 0 st (by omega) h0
    simpa using this
  intro r
  induction r with
  | zero =>
    intro k st hk hinv
    simp at hk; subst hk
    exact ⟨st, hinv, rfl⟩
  | succ r ih =>
    intro k st hk hinv
    obtain ⟨st1, h1, hinv1⟩ := hstep k st (by omega) hinv
    obtain ⟨st', hinv', hloop⟩ := ih (k + 1) st1 (by omega) hinv1
    refine ⟨st', hinv', ?_⟩
    simp only [execLoop, h1, Option.bind_eq_bind, Option.bind_some]
    have : l + BitVec.ofNat 64 k + 1 = l + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [this]; exact hloop

/-- Loop rule for `loop i lo hi body` with bounds already evaluated. -/
theorem exec_loop_inv {st : State} {i : String} {lo hi : Expr} {body : Stmt} {Inv : Nat → State → Prop}
    {l h : BitVec 64} (hl : eval st lo = some (.u64 l)) (hh : eval st hi = some (.u64 h))
    (hstep : ∀ k st, k < h.toNat - l.toNat → Inv k st →
      ∃ st', exec body (st.setLocal i (.u64 (l + BitVec.ofNat 64 k))) = some st' ∧ Inv (k + 1) st')
    (h0 : Inv 0 st) :
    ∃ st', Inv (h.toNat - l.toNat) st' ∧
      exec (.loop i lo hi body) st = some (st'.setLocal i (.u64 (l + BitVec.ofNat 64 (h.toNat - l.toNat)))) := by
  obtain ⟨st', hinv, hx⟩ := execLoop_inv (body := exec body) (i := i) (Inv := Inv) l _ hstep st h0
  exact ⟨st', hinv, exec_loop_iff.mpr ⟨l, h, hl, hh, hx⟩⟩

/-- Loop rule for the common case `for (i = 0; i < hi; i++)`. -/
theorem exec_for0 {st : State} {i : String} {hi : Expr} {body : Stmt} {Inv : Nat → State → Prop}
    {n : Nat} (hn : n < 2 ^ 64) (hh : eval st hi = some (.u64 (BitVec.ofNat 64 n)))
    (hstep : ∀ k st, k < n → Inv k st →
      ∃ st', exec body (st.setLocal i (.u64 (BitVec.ofNat 64 k))) = some st' ∧ Inv (k + 1) st')
    (h0 : Inv 0 st) :
    ∃ st', Inv n st' ∧
      exec (.loop i (.lit (.u64 (BitVec.ofNat 64 0))) hi body) st =
        some (st'.setLocal i (.u64 (BitVec.ofNat 64 n))) := by
  have hn' : (BitVec.ofNat 64 n).toNat - (BitVec.ofNat 64 0).toNat = n := by
    simp [Nat.mod_eq_of_lt hn]
  obtain ⟨st', hinv, hx⟩ := exec_loop_inv (Inv := Inv) (st := st) (i := i) (body := body)
    (lo := .lit (.u64 (BitVec.ofNat 64 0))) (l := BitVec.ofNat 64 0) (h := BitVec.ofNat 64 n) rfl hh
    (by rw [hn']; intro k st hk hI; simpa using hstep k st hk hI) h0
  rw [hn'] at hinv hx
  exact ⟨st', hinv, by simpa using hx⟩

/-! ## Early-exit loops -/

theorem execLoopCond_inv {body : State → Option State} {cond : State → Option Val} {i : String}
    {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hstep : ∀ k st, k < n → Inv k st →
      (cond (st.setLocal i (.u64 (BitVec.ofNat 64 k))) = some (.bool false) ∧
        Q (st.setLocal i (.u64 (BitVec.ofNat 64 k)))) ∨
      (cond (st.setLocal i (.u64 (BitVec.ofNat 64 k))) = some (.bool true) ∧
        ∃ st', body (st.setLocal i (.u64 (BitVec.ofNat 64 k))) = some st' ∧ Inv (k + 1) st'))
    (hdone : ∀ st, Inv n st → Q (st.setLocal i (.u64 (BitVec.ofNat 64 n)))) :
    ∀ m k st, k + m = n → Inv k st →
      ∃ st', execLoopCond body cond i (BitVec.ofNat 64 k) m st = some st' ∧ Q st' := by
  intro m
  induction m with
  | zero =>
    intro k st hk hI
    simp only [Nat.add_zero] at hk; subst hk
    exact ⟨_, rfl, hdone st hI⟩
  | succ m ih =>
    intro k st hk hI
    rcases hstep k st (by omega) hI with ⟨hc, hQ⟩ | ⟨hc, st', hb, hI'⟩
    · exact ⟨_, by simp [execLoopCond, hc], hQ⟩
    · obtain ⟨st'', hx, hQ⟩ := ih (k + 1) st' (by omega) hI'
      refine ⟨st'', ?_, hQ⟩
      simp only [execLoopCond, hc, hb, Option.bind_eq_bind, Option.bind_some]
      rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) by
        apply BitVec.eq_of_toNat_eq; simp]
      exact hx

/-- **Loop rule for early-exit loops** `for i in 0..hi while c`.  At each step
with invariant `Inv k`, either the condition is false and the exit predicate `Q`
holds (the loop ends with `i = k`), or it is true and the body re-establishes
the invariant; after `n` steps, `Q` holds with `i = n`. -/
theorem exec_forCond {st : State} {i : String} {hi c : Expr} {body : Stmt}
    {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hn : n < 2 ^ 64) (hh : eval st hi = some (.u64 (BitVec.ofNat 64 n)))
    (hstep : ∀ k st, k < n → Inv k st →
      (eval (st.setLocal i (.u64 (BitVec.ofNat 64 k))) c = some (.bool false) ∧
        Q (st.setLocal i (.u64 (BitVec.ofNat 64 k)))) ∨
      (eval (st.setLocal i (.u64 (BitVec.ofNat 64 k))) c = some (.bool true) ∧
        ∃ st', exec body (st.setLocal i (.u64 (BitVec.ofNat 64 k))) = some st' ∧ Inv (k + 1) st'))
    (hdone : ∀ st, Inv n st → Q (st.setLocal i (.u64 (BitVec.ofNat 64 n))))
    (h0 : Inv 0 st) :
    ∃ st', exec (.loopCond i (.lit (.u64 (BitVec.ofNat 64 0))) hi c body) st = some st' ∧ Q st' := by
  have hn' : (BitVec.ofNat 64 n).toNat - (BitVec.ofNat 64 0).toNat = n := by
    simp [Nat.mod_eq_of_lt hn]
  obtain ⟨st', hx, hQ⟩ := execLoopCond_inv (body := exec body) (cond := fun s => eval s c) (i := i)
    (Inv := Inv) (Q := Q) hstep hdone n 0 st (by omega) h0
  refine ⟨st', ?_, hQ⟩
  rw [exec_loopCond_iff]
  exact ⟨_, _, rfl, hh, by rw [hn']; exact hx⟩

end LeanHPC.IR
