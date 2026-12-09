/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Efficient executable semantics (test oracle)

The reference semantics (`IR.exec`) represents states as functions, which is
convenient for proofs but makes execution quadratic in the number of updates.
This module gives an executable semantics over hash maps and arrays and proves
that it computes exactly the same results (`Fast.run_eq`).  It is used to
compute expected values for differential testing; it is not trusted.
-/
import LeanHPC.IR.Semantics
import Std.Data.HashMap

namespace LeanHPC.IR.Fast

open Std

structure FBuf where
  elt : IntTy
  data : Array (Option Val)

def FBuf.toBuf (b : FBuf) : Buf := { elt := b.elt, size := b.data.size, data := fun i => b.data[i]?.join }

def FBuf.ofBuf (b : Buf) : FBuf := { elt := b.elt, data := ((List.range b.size).map b.data).toArray }

theorem FBuf.toBuf_ofBuf_data (b : Buf) (i : Nat) (hi : i < b.size) : (FBuf.ofBuf b).toBuf.data i = b.data i := by
  simp [FBuf.toBuf, FBuf.ofBuf, hi]

structure FState where
  locals : HashMap String Val
  arrs : HashMap String FBuf

def FState.toState (s : FState) : State := ⟨fun x => s.locals[x]?, fun x => s.arrs[x]?.map FBuf.toBuf⟩

def FState.setLocal (s : FState) (x : String) (v : Val) : FState := { s with locals := s.locals.insert x v }
def FState.setArr (s : FState) (a : String) (b : FBuf) : FState := { s with arrs := s.arrs.insert a b }

theorem toState_setLocal (s : FState) (x : String) (v : Val) :
    (s.setLocal x v).toState = s.toState.setLocal x v := by
  simp only [FState.toState, FState.setLocal, State.setLocal, State.mk.injEq, and_true]
  funext y
  rw [HashMap.getElem?_insert]
  by_cases h : y = x
  · subst h; simp
  · simp [h, Ne.symm h]

theorem toState_setArr (s : FState) (a : String) (fb : FBuf) (b : Buf) (h : fb.toBuf = b) :
    (s.setArr a fb).toState = s.toState.setArr a b := by
  simp only [FState.toState, FState.setArr, State.setArr, State.mk.injEq, true_and]
  funext y
  rw [HashMap.getElem?_insert]
  by_cases hy : y = a
  · subst hy; simp [h]
  · simp [hy, Ne.symm hy]

def eval (s : FState) : Expr → Option Val
  | .var x => s.locals[x]?
  | .lit v => some v
  | .un op e => do evalUn op (← eval s e)
  | .bin op a b => do evalBin op (← eval s a) (← eval s b)
  | .cast t e => do
      let v ← eval s e
      some (evalCast t v)
  | .load a i => do
      let buf ← s.arrs[a]?
      let .u64 iv ← eval s i | none
      if iv.toNat < buf.data.size then buf.data[iv.toNat]?.join else none
  | .select c a b => do
      let .bool cv ← eval s c | none
      let va ← eval s a
      let vb ← eval s b
      some (if cv then va else vb)
  | .vred op x =>
      match s.locals[x]? with
      | some (.v256 w) => some (.u32 (op.eval w))
      | _ => none

theorem eval_eq (s : FState) (e : Expr) : eval s e = IR.eval s.toState e := by
  induction e with
  | var x => rfl
  | lit v => rfl
  | un op e ih => simp only [eval, IR.eval, ih]
  | bin op a b iha ihb => simp only [eval, IR.eval, iha, ihb]
  | cast t e ih => simp only [eval, IR.eval, ih]
  | load a i ih =>
    simp only [eval, IR.eval, ih, FState.toState]
    cases s.arrs[a]? <;> simp [FBuf.toBuf] <;> rfl
  | select c a b ihc iha ihb => simp only [eval, IR.eval, ihc, iha, ihb]; rfl
  | vred op x => rfl

def veval (s : FState) : VExpr → Option (BitVec 256)
  | .var x =>
      match s.locals[x]? with
      | some (.v256 w) => some w
      | _ => none
  | .load a i => do
      let buf ← s.arrs[a]?
      let .u64 iv ← eval s i | none
      buf.toBuf.vread iv.toNat
  | .splat op e => do
      let v ← eval s e
      if v.ty = .int (splatTy op) then some (op.eval v.toNat) else none
  | .un op a => do some (op.eval (← veval s a))
  | .bin op a b => do some (op.eval (← veval s a) (← veval s b))
  | .tern op a b c => do some (op.eval (← veval s a) (← veval s b) (← veval s c))

theorem veval_eq (s : FState) (e : VExpr) : veval s e = IR.veval s.toState e := by
  induction e with
  | var x => rfl
  | load a i =>
    simp only [veval, IR.veval, eval_eq, FState.toState]
    cases s.arrs[a]? <;> rfl
  | splat op e => simp only [veval, IR.veval, eval_eq]
  | un op a ih => simp only [veval, IR.veval, ih]
  | bin op a b iha ihb => simp only [veval, IR.veval, iha, ihb]
  | tern op a b c iha ihb ihc => simp only [veval, IR.veval, iha, ihb, ihc]

/-- Write `f 0 … f (n-1)` at positions `i … i + n - 1`. -/
def setRun (d : Array (Option Val)) (i : Nat) (f : Nat → Option Val) : Nat → Array (Option Val)
  | 0 => d
  | n + 1 => (setRun d i f n).setIfInBounds (i + n) (f n)

theorem setRun_size (d : Array (Option Val)) (i : Nat) (f : Nat → Option Val) (n : Nat) :
    (setRun d i f n).size = d.size := by
  induction n with
  | zero => rfl
  | succ n ih => simp [setRun, ih]

theorem setRun_get (d : Array (Option Val)) (i : Nat) (f : Nat → Option Val) (n : Nat) (j : Nat)
    (hn : i + n ≤ d.size) :
    (setRun d i f n)[j]? = if i ≤ j ∧ j < i + n then some (f (j - i)) else d[j]? := by
  induction n with
  | zero => simp [setRun]; omega
  | succ n ih =>
    simp only [setRun]
    rw [Array.getElem?_setIfInBounds, ih (by omega)]
    by_cases h : i + n = j
    · subst h; simp [setRun_size]; omega
    · simp only [h, ite_false]
      by_cases h2 : i ≤ j ∧ j < i + n
      · simp [h2, show i ≤ j ∧ j < i + (n + 1) from ⟨h2.1, by omega⟩]
      · rw [ite_eq_right_iff.2 (fun h3 => absurd h3 h2), ite_eq_right_iff.2 (fun h3 => absurd ⟨h3.1, by omega⟩ h2)]

def FBuf.vwrite (b : FBuf) (i : Nat) (x : BitVec 256) : FBuf :=
  { b with data := (setRun b.data i
      (fun j => some (Val.ofNat b.elt (Vec.lane b.elt.width x j).toNat)) (256 / b.elt.width)) }

theorem FBuf.vwrite_toBuf (b : FBuf) (i : Nat) (x : BitVec 256) (h : i + b.toBuf.vlen ≤ b.toBuf.size) :
    (b.vwrite i x).toBuf = b.toBuf.vwrite i x := by
  obtain ⟨elt, data⟩ := b
  have h' : i + 256 / elt.width ≤ data.size := h
  dsimp only [FBuf.vwrite, FBuf.toBuf, Buf.vwrite]
  rw [setRun_size]
  congr 1
  funext j
  rw [setRun_get _ _ _ _ _ h']
  by_cases hj : i ≤ j ∧ j < i + 256 / elt.width
  · have hj' : i ≤ j ∧ j < i + (Buf.mk elt data.size (fun i => data[i]?.join)).vlen := hj
    simp [hj, hj']
  · have hj' : ¬ (i ≤ j ∧ j < i + (Buf.mk elt data.size (fun i => data[i]?.join)).vlen) := hj
    simp [hj, hj']

def execLoop (body : FState → Option FState) (i : String) : BitVec 64 → Nat → FState → Option FState
  | k, 0, st => some (st.setLocal i (.u64 k))
  | k, n + 1, st => do
      let st' ← body (st.setLocal i (.u64 k))
      execLoop body i (k + 1) n st'

def execLoopCond (body : FState → Option FState) (cond : FState → Option Val) (i : String) :
    BitVec 64 → Nat → FState → Option FState
  | k, 0, st => some (st.setLocal i (.u64 k))
  | k, n + 1, st =>
      match cond (st.setLocal i (.u64 k)) with
      | some (.bool true) => do
          let st' ← body (st.setLocal i (.u64 k))
          execLoopCond body cond i (k + 1) n st'
      | some (.bool false) => some (st.setLocal i (.u64 k))
      | _ => none

def exec : Stmt → FState → Option FState
  | .skip, st => some st
  | .assign x e, st => do
      let v ← eval st e
      some (st.setLocal x v)
  | .store a i e, st => do
      let buf ← st.arrs[a]?
      let .u64 iv ← eval st i | none
      let v ← eval st e
      if iv.toNat < buf.data.size ∧ v.ty = .int buf.elt then
        some (st.setArr a { buf with data := buf.data.setIfInBounds iv.toNat (some v) })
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
      let buf ← st.arrs[a]?
      let .u64 iv ← eval st i | none
      let w ← veval st e
      if iv.toNat + 256 / buf.elt.width ≤ buf.data.size then some (st.setArr a (buf.vwrite iv.toNat w)) else none
  | .loopCond i lo hi c body, st => do
      let .u64 l ← eval st lo | none
      let .u64 h ← eval st hi | none
      execLoopCond (exec body) (fun s => eval s c) i l (h.toNat - l.toNat) st

theorem execLoopCond_eq (body : FState → Option FState) (body' : State → Option State)
    (hb : ∀ s, (body s).map FState.toState = body' s.toState) (c : Expr) (i : String) :
    ∀ n k s, (execLoopCond body (fun s => IR.eval s.toState c) i k n s).map FState.toState =
      IR.execLoopCond body' (fun s => IR.eval s c) i k n s.toState := by
  intro n
  induction n with
  | zero => intro k s; simp [execLoopCond, IR.execLoopCond, toState_setLocal]
  | succ n ih =>
    intro k s
    have h := hb (s.setLocal i (.u64 k))
    rw [toState_setLocal] at h
    simp only [execLoopCond, IR.execLoopCond, toState_setLocal]
    cases hc : IR.eval (s.toState.setLocal i (.u64 k)) c with
    | none => rfl
    | some cv =>
      cases cv <;> try rfl
      rename_i b
      cases b
      · simp [toState_setLocal]
      · simp only [Option.bind_eq_bind]
        cases hs : body (s.setLocal i (.u64 k)) with
        | none => rw [hs] at h; simp at h; rw [← h]; rfl
        | some s' => rw [hs] at h; simp at h; rw [← h]; simp [ih]

theorem execLoop_eq (body : FState → Option FState) (body' : State → Option State)
    (hb : ∀ s, (body s).map FState.toState = body' s.toState) (i : String) :
    ∀ n k s, (execLoop body i k n s).map FState.toState = IR.execLoop body' i k n s.toState := by
  intro n
  induction n with
  | zero => intro k s; simp [execLoop, IR.execLoop, toState_setLocal]
  | succ n ih =>
    intro k s
    have h := hb (s.setLocal i (.u64 k))
    rw [toState_setLocal] at h
    simp only [execLoop, IR.execLoop, Option.bind_eq_bind]
    cases hs : body (s.setLocal i (.u64 k)) with
    | none => rw [hs] at h; simp at h; rw [← h]; rfl
    | some s' => rw [hs] at h; simp at h; rw [← h]; simp [ih]

theorem exec_eq (st : Stmt) : ∀ s, (exec st s).map FState.toState = IR.exec st s.toState := by
  induction st with
  | skip => intro s; rfl
  | assign x e => intro s; simp only [exec, IR.exec, eval_eq]; cases IR.eval s.toState e <;> simp [toState_setLocal]
  | store a i e =>
    intro s
    simp only [exec, IR.exec, eval_eq]
    have hA : s.toState.arrs a = (s.arrs[a]?).map FBuf.toBuf := rfl
    rw [hA]
    cases hb : s.arrs[a]? with
    | none => rfl
    | some fb =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      cases hi : IR.eval s.toState i with
      | none => rfl
      | some iv =>
        cases iv <;> try rfl
        rename_i iv
        cases he : IR.eval s.toState e with
        | none => rfl
        | some v =>
          simp only [Option.bind_some]
          by_cases hc : iv.toNat < fb.data.size ∧ v.ty = .int fb.elt
          · rw [ite_eq_left hc, ite_eq_left (show iv.toNat < fb.toBuf.size ∧ v.ty = .int fb.toBuf.elt from hc)]
            have := toState_setArr s a { fb with data := fb.data.setIfInBounds iv.toNat (some v) }
              ((FBuf.toBuf fb).write iv.toNat v) (by
                simp only [FBuf.toBuf, Buf.write, Buf.mk.injEq, Array.size_setIfInBounds, true_and]
                funext j
                rw [Array.getElem?_setIfInBounds]
                by_cases hj : j = iv.toNat
                · subst hj; simp [hc.1]
                · simp [hj, Ne.symm hj])
            simpa [FState.toState, FBuf.toBuf] using this
          · rw [ite_eq_right hc, ite_eq_right (show ¬ (iv.toNat < fb.toBuf.size ∧ v.ty = .int fb.toBuf.elt) from hc)]; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    intro s
    simp only [exec, IR.exec, Option.bind_eq_bind]
    have h := ih₁ s
    cases hs : exec s₁ s with
    | none => rw [hs] at h; simp at h; rw [← h]; rfl
    | some s' => rw [hs] at h; simp at h; rw [← h]; simp [ih₂]
  | ite c s₁ s₂ ih₁ ih₂ =>
    intro s
    simp only [exec, IR.exec, eval_eq]
    cases IR.eval s.toState c with
    | none => rfl
    | some cv => cases cv <;> try rfl
                 rename_i b; cases b <;> simp [ih₁, ih₂]
  | loop i lo hi body ih =>
    intro s
    simp only [exec, IR.exec, eval_eq]
    cases IR.eval s.toState lo with
    | none => rfl
    | some l =>
      cases l <;> try rfl
      cases IR.eval s.toState hi with
      | none => rfl
      | some h =>
        cases h <;> try rfl
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact execLoop_eq _ _ ih i _ _ s
  | vassign x e =>
    intro s; simp only [exec, IR.exec, veval_eq]; cases IR.veval s.toState e <;> simp [toState_setLocal]
  | vstore a i e =>
    intro s
    simp only [exec, IR.exec, eval_eq, veval_eq]
    have hA : s.toState.arrs a = (s.arrs[a]?).map FBuf.toBuf := rfl
    rw [hA]
    cases hb : s.arrs[a]? with
    | none => rfl
    | some fb =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      cases hi : IR.eval s.toState i with
      | none => rfl
      | some iv =>
        cases iv <;> try rfl
        rename_i iv
        cases he : IR.veval s.toState e with
        | none => rfl
        | some w =>
          simp only [Option.bind_some]
          by_cases hc : iv.toNat + 256 / fb.elt.width ≤ fb.data.size
          · have hc' : iv.toNat + fb.toBuf.vlen ≤ fb.toBuf.size := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp only [Option.map_some, Option.some.injEq]
            exact toState_setArr s a _ _ (FBuf.vwrite_toBuf fb iv.toNat w hc')
          · have hc' : ¬ (iv.toNat + fb.toBuf.vlen ≤ fb.toBuf.size) := hc
            rw [ite_eq_right hc, ite_eq_right hc']; rfl
  | loopCond i lo hi c body ih =>
    intro s
    simp only [exec, IR.exec, eval_eq]
    cases IR.eval s.toState lo with
    | none => rfl
    | some l =>
      cases l <;> try rfl
      cases IR.eval s.toState hi with
      | none => rfl
      | some h =>
        cases h <;> try rfl
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact execLoopCond_eq _ _ ih c i _ _ s

/-- Fast `initState`: maps built so that the first occurrence of a name wins, as
with `List.lookup`. -/
def buildLocals : List (String × Arg) → HashMap String Val
  | [] => ∅
  | (x, .scalar v) :: rest => (buildLocals rest).insert x v
  | (x, .array _) :: rest => (buildLocals rest).erase x

def buildArrs : List (String × Arg) → HashMap String FBuf
  | [] => ∅
  | (x, .array b) :: rest => (buildArrs rest).insert x (FBuf.ofBuf b)
  | (x, .scalar _) :: rest => (buildArrs rest).erase x

theorem buildLocals_get (l : List (String × Arg)) (x : String) :
    (buildLocals l)[x]? = match l.lookup x with
      | some (.scalar v) => some v
      | _ => none := by
  induction l with
  | nil => simp [buildLocals]
  | cons p rest ih =>
    obtain ⟨y, a⟩ := p
    by_cases h : x = y
    · subst h; cases a <;> simp [buildLocals, List.lookup]
    · cases a <;> simp [buildLocals, List.lookup, HashMap.getElem?_insert, HashMap.getElem?_erase, ih,
        Ne.symm h, show (x == y) = false by simp [h]]

theorem buildArrs_get (l : List (String × Arg)) (x : String) :
    (buildArrs l)[x]? = match l.lookup x with
      | some (.array b) => some (FBuf.ofBuf b)
      | _ => none := by
  induction l with
  | nil => simp [buildArrs]
  | cons p rest ih =>
    obtain ⟨y, a⟩ := p
    by_cases h : x = y
    · subst h; cases a <;> simp [buildArrs, List.lookup]
    · cases a <;> simp [buildArrs, List.lookup, HashMap.getElem?_insert, HashMap.getElem?_erase, ih,
        Ne.symm h, show (x == y) = false by simp [h]]

/-- `ofBuf` then `toBuf` is the identity on buffers whose cells beyond the size
are uninitialised (true for all buffers built by `Buf.ofList`/`Buf.uninit`). -/
def _root_.LeanHPC.IR.Buf.Clean (b : Buf) : Prop := ∀ i, b.size ≤ i → b.data i = none

theorem toBuf_ofBuf (b : Buf) (hb : b.Clean) : (FBuf.ofBuf b).toBuf = b := by
  obtain ⟨elt, size, data⟩ := b
  simp only [FBuf.toBuf, FBuf.ofBuf, List.size_toArray, List.length_map, List.length_range, Buf.mk.injEq,
    true_and]
  funext i
  by_cases hi : i < size
  · simp [hi]
  · simp [hi]; exact (hb i (by simpa using hi)).symm

theorem mem_of_lookup {β : Type} : ∀ {l : List (String × β)} {x : String} {v : β},
    l.lookup x = some v → (x, v) ∈ l
  | [], _, _, h => by simp at h
  | (y, w) :: rest, x, v, h => by
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h; subst h; simp
    · simp only [List.lookup, show (x == y) = false by simp [hxy]] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

def initF (ps : List (String × ParamKind)) (as : List Arg) : Option FState :=
  if ps.length = as.length ∧ (ps.zip as).all (fun (p, a) => argOK p.2 a) then
    some ⟨buildLocals ((ps.map Prod.fst).zip as), buildArrs ((ps.map Prod.fst).zip as)⟩
  else none

def Arg.Clean : Arg → Prop
  | .scalar _ => True
  | .array b => Buf.Clean b

theorem initF_eq (ps : List (String × ParamKind)) (as : List Arg) (hc : ∀ a ∈ as, Arg.Clean a) :
    (initF ps as).map FState.toState = initState ps as := by
  simp only [initF, initState]
  split
  · simp only [Option.map_some, Option.some.injEq, FState.toState, State.mk.injEq]
    constructor
    · funext x; rw [buildLocals_get]; rfl
    · funext x; rw [buildArrs_get]
      cases h : ((ps.map Prod.fst).zip as).lookup x with
      | none => rfl
      | some a =>
        cases a with
        | scalar v => rfl
        | array b =>
          have hmem : (x, Arg.array b) ∈ (ps.map Prod.fst).zip as := mem_of_lookup h
          have := hc _ (List.of_mem_zip hmem).2
          simp [toBuf_ofBuf b this]
  · rfl

def run (f : Func) (args : List Arg) : Option (Val × FState) := do
  let st ← initF f.params args
  let st' ← exec f.body st
  let v ← eval st' f.ret
  some (v, st')

/-- The fast interpreter computes exactly `Func.run`. -/
theorem run_eq (f : Func) (args : List Arg) (hc : ∀ a ∈ args, Arg.Clean a) :
    (run f args).map (fun p => (p.1, p.2.toState)) = f.run args := by
  have hi := initF_eq f.params args hc
  simp only [run, Func.run, Option.bind_eq_bind]
  cases h0 : initF f.params args with
  | none => rw [h0] at hi; simp at hi; rw [← hi]; rfl
  | some s0 =>
    rw [h0] at hi; simp at hi; rw [← hi]; simp only [Option.bind_some]
    have he := exec_eq f.body s0
    cases h1 : exec f.body s0 with
    | none => rw [h1] at he; simp at he; rw [← he]; rfl
    | some s1 =>
      rw [h1] at he; simp at he; rw [← he]; simp only [Option.bind_some, eval_eq]
      cases IR.eval s1.toState f.ret <;> rfl

end LeanHPC.IR.Fast
