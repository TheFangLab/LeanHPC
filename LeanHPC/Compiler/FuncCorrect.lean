/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of function compilation (the backend's headline theorem)

`compileFunc_correct`: let `f` be an IR function and `cf = compileFunc f`.
If `f.run args` returns `v` with final state `st'`, then calling `cf` in MiniC
with the C images of the arguments — scalar arguments as C integers, the array
argument at position `k` as a pointer to (offset 0 of) memory block `k` holding
the C image of the buffer — terminates without undefined behaviour, returns the
C image of `v`, and leaves in each block the C image of the final IR buffer.
-/
import LeanHPC.Compiler.StmtCorrect

set_option linter.unusedSimpArgs false

namespace LeanHPC.Compiler

open IR C

/-! ## Argument translation -/

/-- C image of a buffer. -/
def bufC (b : Buf) : CBlock :=
  { elt := cty b.elt, size := b.size, data := fun i => (b.data i).map (fun v => (v.toNat : Int)) }

/-- C image of the argument at position `k`. -/
def argC (k : Nat) : Arg → CVal
  | .scalar v => valC v
  | .array _ => .ptr k 0

/-- C argument values. -/
def argsC (as : List Arg) : List CVal := as.mapIdx argC

/-- Initial C memory: the array argument at position `k` lives in block `k`. -/
def memC (as : List Arg) : CMem := fun k =>
  match as[k]? with
  | some (.array b) => some (bufC b)
  | _ => none

/-- Well-typed arguments: every initialised buffer cell has the buffer's type. -/
def _root_.LeanHPC.IR.Arg.WT : Arg → Prop
  | .scalar _ => True
  | .array b => ∀ i v, i < b.size → b.data i = some v → v.ty = .int b.elt

/-! ## List lemmas -/

theorem lookup_zip {β : Type} (names : List String) (as : List β) (x : String) :
    (names.zip as).lookup x = if x ∈ names then as[names.idxOf x]? else none := by
  induction names generalizing as with
  | nil => simp
  | cons n ns ih =>
    cases as with
    | nil => split <;> simp
    | cons a as =>
      by_cases h : x = n
      · subst h; simp [List.lookup]
      · have hb : (x == n) = false := by simp [h]
        have hb' : (n == x) = false := by simp [Ne.symm h]
        rw [List.zip_cons_cons, List.lookup, hb, ih, List.idxOf_cons, hb']
        by_cases hx : x ∈ ns
        · rw [ite_eq_left hx, ite_eq_left (List.mem_cons_of_mem _ hx)]; simp
        · rw [ite_eq_right hx, ite_eq_right (by simp [h, hx])]

theorem lookup_pairs {β : Type} (ps : List (String × β)) (x : String) :
    ps.lookup x = if x ∈ ps.map Prod.fst then (ps[(ps.map Prod.fst).idxOf x]?).map Prod.snd else none := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨n, b⟩ := p
    by_cases h : x = n
    · subst h; simp [List.lookup]
    · have hb : (x == n) = false := by simp [h]
      have hb' : (n == x) = false := by simp [Ne.symm h]
      rw [List.lookup, hb, ih, List.map_cons, List.idxOf_cons, hb']
      by_cases hx : x ∈ ps.map Prod.fst
      · rw [ite_eq_left hx, ite_eq_left (List.mem_cons_of_mem _ hx)]; simp
      · rw [ite_eq_right hx, ite_eq_right (by simp at hx ⊢; exact ⟨h, hx⟩)]

theorem idxOf_lt {l : List String} {x : String} (h : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_of_mem h

theorem getElem_idxOf' {l : List String} {x : String} (h : x ∈ l) : l[l.idxOf x]'(idxOf_lt h) = x :=
  List.getElem_idxOf (idxOf_lt h)

/-! ## The typing environment of the compiled function -/

theorem lookup_map_snd {β γ : Type} (ps : List (String × β)) (g : β → γ) (x : String) :
    (ps.map (fun p => (p.1, g p.2))).lookup x = (ps.lookup x).map g := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨n, b⟩ := p
    by_cases h : x = n
    · subst h; simp [List.lookup]
    · have h' : (x == n) = false := by simpa using h
      simp [List.lookup, h', ih]

theorem compileFunc_some {f : Func} {cf : CFunc} (h : compileFunc f = some cf) :
    f.check = true ∧ ∃ body ret, compileStmt f.tyEnv f.body = some body ∧
      compileExpr f.tyEnv f.ret = some ret ∧
      cf = { name := f.name, params := f.params.map (fun p => (p.1, kindC p.2)),
             locals := f.locals.map (fun p => (p.1, tyC p.2)), body := body, ret := ret,
             retTy := tyC f.retTy, vlocals := f.vlocals } := by
  unfold compileFunc at h
  cases hc : f.check <;> simp [hc] at h
  cases hb : compileStmt f.tyEnv f.body <;> simp [hb] at h
  cases hr : compileExpr f.tyEnv f.ret <;> simp [hr] at h
  exact ⟨rfl, _, _, rfl, rfl, h.symm⟩

theorem compileFunc_tyEnv {f : Func} {cf : CFunc} (hc : compileFunc f = some cf) :
    cf.tyEnv = cTyEnv f.tyEnv := by
  obtain ⟨_, body, ret, _, _, rfl⟩ := compileFunc_some hc
  · funext x
    have h1 := lookup_map_snd f.params kindC x
    have h2 := lookup_map_snd f.locals tyC x
    simp only [CFunc.tyEnv, cTyEnv, Func.tyEnv] at h1 h2 ⊢
    rw [h1, h2]
    cases f.params.lookup x <;> cases f.locals.lookup x <;> simp [kindC]

/-! ## The initial states are related -/

theorem names_map (f : Func) :
    (f.params.map (fun p => (p.1, kindC p.2))).map Prod.fst = f.params.map Prod.fst := by
  simp [List.map_map]

theorem init_rel (f : Func) (args : List Arg) (hwt : ∀ a ∈ args, a.WT) (st0 : IR.State)
    (hnv : f.params.all (fun p => p.2 != .scalar .v256) = true)
    (h0 : initState f.params args = some st0) :
    ∃ env0, initEnv (f.params.map (fun p => (p.1, kindC p.2))) (argsC args) = some env0 ∧
      Rel f.tyEnv (fun a => (f.params.map Prod.fst).idxOf a) st0 ⟨env0, memC args⟩ := by
  simp only [initState] at h0
  split at h0
  · rename_i hok
    obtain ⟨hlen, hall⟩ := hok
    simp at h0; subst h0
    rw [List.all_eq_true] at hall
    -- argument at position k fits parameter k
    have hfit : ∀ k (hk : k < f.params.length), argOK (f.params[k]).2 (args[k]'(by rw [← hlen]; exact hk)) = true := by
      intro k hk
      have hmem : (f.params[k], args[k]'(by rw [← hlen]; exact hk)) ∈ f.params.zip args := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp; omega, by simp⟩
      exact hall _ hmem
    have hnl : (f.params.map Prod.fst).length = f.params.length := by simp
    refine ⟨fun x => ((f.params.map Prod.fst).zip (argsC args)).lookup x, ?_, ?_⟩
    · simp only [initEnv]
      rw [ite_eq_left]
      · simp [List.map_map]; rfl
      · refine ⟨by simp [argsC, hlen], ?_⟩
        rw [List.all_eq_true]
        intro pa hpa
        rw [List.mem_iff_getElem] at hpa
        obtain ⟨k, hk, hpk⟩ := hpa
        simp at hk
        have hk1 : k < f.params.length := by omega
        subst hpk
        have hf := hfit k hk1
        have hnvk : (f.params[k]).2 ≠ .scalar .v256 := by
          have := List.all_eq_true.1 hnv _ (List.getElem_mem hk1); simpa using this
        simp only [List.getElem_zip, List.getElem_map, argsC, List.getElem_mapIdx]
        generalize f.params[k] = p at hf hnvk
        generalize args[k] = a at hf
        obtain ⟨x, kd⟩ := p
        cases kd <;> cases a <;> simp [argOK, kindC, argC, cargOK, valC] at hf ⊢
        · subst hf; exact ⟨rfl, tyC_inRange _ _ rfl (fun h => hnvk (by rw [h]))⟩
    · -- helper: decode a lookup hit
      have hlk : ∀ x, ((f.params.map Prod.fst).zip args).lookup x = if x ∈ (f.params.map Prod.fst) then args[(f.params.map Prod.fst).idxOf x]? else none :=
        lookup_zip (f.params.map Prod.fst) args
      have hpk : ∀ x, f.params.lookup x =
          if x ∈ (f.params.map Prod.fst) then (f.params[(f.params.map Prod.fst).idxOf x]?).map Prod.snd else none := lookup_pairs f.params
      constructor
      · intro x v hx
        simp only at hx
        by_cases hxn : x ∈ (f.params.map Prod.fst)
        · have hk := idxOf_lt hxn
          rw [hnl] at hk
          have hka : (f.params.map Prod.fst).idxOf x < args.length := by omega
          rw [hlk x, ite_eq_left hxn, List.getElem?_eq_getElem hka] at hx
          have hf := hfit _ hk
          have hΓ : f.tyEnv x = some (f.params[(f.params.map Prod.fst).idxOf x]).2 := by
            simp [Func.tyEnv, hpk x, hxn, List.getElem?_eq_getElem hk]
          generalize hp : f.params[(f.params.map Prod.fst).idxOf x] = p at hf hΓ
          generalize ha : args[(f.params.map Prod.fst).idxOf x] = a at hf hx
          obtain ⟨y, kd⟩ := p
          cases a <;> simp at hx
          subst hx
          cases kd <;> simp [argOK] at hf
          subst hf
          refine Or.inl ⟨hΓ, ?_⟩
          simp [lookup_zip, hxn, argsC, List.getElem?_mapIdx, List.getElem?_eq_getElem hka, ha, argC]
        · rw [hlk x, ite_eq_right hxn] at hx; simp at hx
      · intro a elt m hΓ
        have han : a ∈ (f.params.map Prod.fst) := by
          by_cases han : a ∈ (f.params.map Prod.fst)
          · exact han
          · exfalso
            have := Func.tyEnv_array hΓ
            simp [hpk a, han] at this
        have hk := idxOf_lt han
        rw [hnl] at hk
        have hka : (f.params.map Prod.fst).idxOf a < args.length := by omega
        have hlkp : f.params[(f.params.map Prod.fst).idxOf a].2 = .array elt m := by
          simp [Func.tyEnv, hpk a, han, List.getElem?_eq_getElem hk] at hΓ
          exact hΓ
        have hf := hfit _ hk
        rw [hlkp] at hf
        generalize ha : args[(f.params.map Prod.fst).idxOf a] = arg at hf
        cases arg with
        | scalar v => simp [argOK] at hf
        | array b =>
          simp [argOK] at hf
          have hwtb : (Arg.array b).WT := hwt _ (by rw [← ha]; exact List.getElem_mem hka)
          refine ⟨b, bufC b, ?_, hf, ?_, ?_, by simp [bufC, hf], by simp [bufC], ?_,
            fun i v h1 h2 => by rw [← hf]; exact hwtb i v h1 h2⟩
          · simp [hlk a, han, List.getElem?_eq_getElem hka, ha]
          · simp [lookup_zip, han, argsC, List.getElem?_mapIdx, List.getElem?_eq_getElem hka, ha, argC]
          · simp [memC, List.getElem?_eq_getElem hka, ha]
          · intro i _; simp [bufC]
      · intro a a' elt elt' m m' ha ha' hidx
        have hmem : ∀ x e mm, f.tyEnv x = some (.array e mm) → x ∈ (f.params.map Prod.fst) := by
          intro x e mm hx
          by_cases hxn : x ∈ (f.params.map Prod.fst)
          · exact hxn
          · exfalso
            have := Func.tyEnv_array hx
            simp [hpk x, hxn] at this
        have h1 := getElem_idxOf' (hmem a elt m ha)
        have h2 := getElem_idxOf' (hmem a' elt' m' ha')
        rw [← h1, ← h2]
        simp [hidx]
  · simp at h0

/-! ## Headline theorem -/

theorem compileFunc_correct (f : Func) (cf : CFunc) (hc : compileFunc f = some cf)
    (args : List Arg) (hwt : ∀ a ∈ args, a.WT) (v : Val) (st' : IR.State)
    (hrun : f.run args = some (v, st')) :
    ∃ mem', cf.Run (argsC args) (memC args) (tyC f.retTy, (v.toNat : Int)) mem' ∧
      ∀ a elt m b, f.tyEnv a = some (.array elt m) → st'.arrs a = some b →
        ∃ cb, mem' ((f.params.map Prod.fst).idxOf a) = some cb ∧ cb.size = b.size ∧
          ∀ i, i < b.size → cb.data i = (b.data i).map (fun v => (v.toNat : Int)) := by
  obtain ⟨hchk, body, ret, hbody, hret, hcf⟩ := compileFunc_some hc
  simp only [Func.check, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨_, hckb⟩, htret⟩, hnv⟩ := hchk
  simp only [Func.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨st0, h0, st1, h1, v1, hv1, hrun⟩ := hrun
  simp at hrun; obtain ⟨rfl, rfl⟩ := hrun
  obtain ⟨env0, henv, hR0⟩ := init_rel f args hwt st0 (by simpa using hnv) h0
  obtain ⟨cst', hx, hR'⟩ := compileStmt_correct f.body body st0 st1 _ hckb hbody hR0 h1
  obtain ⟨hty, hcr⟩ := compileExpr_correct hR' f.ret ret f.retTy _ hret htret hv1
  have htyenv := compileFunc_tyEnv hc
  refine ⟨cst'.mem, ?_, ?_⟩
  · have hrt : cf.retTy = tyC f.retTy := by rw [hcf]
    rw [← hrt]
    refine CFunc.Run.intro env0 cst' (tyC f.retTy) (v1.toNat : Int) (v1.toNat : Int) (by rw [hcf]; exact henv) ?_ ?_ ?_
    · rw [htyenv, hcf]; exact hx
    · rw [htyenv, hcf]; exact hcr
    · rw [hrt]; exact convert_tyC f.retTy _ hty (typeOf_ne_v256 _ _ _ htret)
  · intro a elt m b ha hb
    obtain ⟨buf, cb, hbuf, _, _, hmem, _, hsize, hdata, _⟩ := hR'.arrs a elt m ha
    rw [hb] at hbuf; cases hbuf
    exact ⟨cb, hmem, hsize, hdata⟩

end LeanHPC.Compiler
