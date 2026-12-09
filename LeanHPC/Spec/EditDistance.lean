/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Edit distance: mathematical specification

* An *alignment* (edit script) of `a` and `b` is a list of operations
  (match `M`, substitution `X`, deletion `D`, insertion `I`) transforming `a`
  into `b` (`Aligns ops a b`).  Its *cost* is the number of non-match
  operations (unit-cost Levenshtein model).
* `IsEditDistance a b d`: `d` is the minimum cost of an alignment of `a` and `b`.
* `editDist` is the classical recursive definition, and
  `editDist_isEditDistance` proves that it computes the minimum alignment cost.
* `editDist_snoc`: the *prefix* recurrence used by all dynamic programming
  algorithms (proved via invariance under reversal).
-/

namespace LeanHPC.Spec

/-- Edit operations (CIGAR-like: `M` = match, `X` = mismatch/substitution,
`D` = deletion from `a`, `I` = insertion of a character of `b`). -/
inductive Op where
  | M | X | D | I
  deriving DecidableEq, Repr

variable {α : Type} [DecidableEq α]

/-- `Aligns ops a b`: the edit script `ops` transforms `a` into `b`. -/
inductive Aligns : List Op → List α → List α → Prop where
  | nil : Aligns [] [] []
  | match_ {ops xs ys} (x : α) : Aligns ops xs ys → Aligns (.M :: ops) (x :: xs) (x :: ys)
  | subst {ops xs ys} (x y : α) : x ≠ y → Aligns ops xs ys → Aligns (.X :: ops) (x :: xs) (y :: ys)
  | del {ops xs ys} (x : α) : Aligns ops xs ys → Aligns (.D :: ops) (x :: xs) ys
  | ins {ops xs ys} (y : α) : Aligns ops xs ys → Aligns (.I :: ops) xs (y :: ys)

/-- Cost of an edit script: number of non-match operations. -/
def cost : List Op → Nat
  | [] => 0
  | .M :: ops => cost ops
  | _ :: ops => cost ops + 1

/-- `d` is the edit distance of `a` and `b`: the minimum cost of an alignment. -/
def IsEditDistance (a b : List α) (d : Nat) : Prop :=
  (∃ ops, Aligns ops a b ∧ cost ops = d) ∧ ∀ ops, Aligns ops a b → d ≤ cost ops

omit [DecidableEq α] in
theorem IsEditDistance.unique {a b : List α} {d d' : Nat}
    (h : IsEditDistance a b d) (h' : IsEditDistance a b d') : d = d' := by
  obtain ⟨⟨ops, hops, hc⟩, hmin⟩ := h
  obtain ⟨⟨ops', hops', hc'⟩, hmin'⟩ := h'
  have := hmin ops' hops'; have := hmin' ops hops; omega

/-- Levenshtein distance, classical recursion. -/
def editDist : List α → List α → Nat
  | [], ys => ys.length
  | x :: xs, [] => xs.length + 1
  | x :: xs, y :: ys =>
      min (min (editDist xs (y :: ys) + 1) (editDist (x :: xs) ys + 1))
        (editDist xs ys + if x = y then 0 else 1)
termination_by xs ys => xs.length + ys.length

@[simp] theorem editDist_nil_left (ys : List α) : editDist [] ys = ys.length := by
  simp [editDist]

@[simp] theorem editDist_nil_right (xs : List α) : editDist xs [] = xs.length := by
  cases xs <;> simp [editDist]

theorem editDist_cons_cons (x y : α) (xs ys : List α) :
    editDist (x :: xs) (y :: ys) =
      min (min (editDist xs (y :: ys) + 1) (editDist (x :: xs) ys + 1))
        (editDist xs ys + if x = y then 0 else 1) := by
  rw [editDist]

/-! ## `editDist` is the minimum alignment cost -/

/-- Every alignment costs at least `editDist`. -/
theorem editDist_le_cost : ∀ {ops : List Op} {a b : List α}, Aligns ops a b → editDist a b ≤ cost ops := by
  intro ops a b h
  induction h with
  | nil => simp [cost]
  | @match_ ops xs ys x _ ih =>
    rw [editDist_cons_cons]; simp [cost]; omega
  | @subst ops xs ys x y hne _ ih =>
    rw [editDist_cons_cons]; simp [cost, hne]; omega
  | @del ops xs ys x _ ih =>
    cases ys with
    | nil => simp [cost] at ih ⊢; omega
    | cons y ys => rw [editDist_cons_cons]; simp [cost]; omega
  | @ins ops xs ys y _ ih =>
    cases xs with
    | nil => simp [cost] at ih ⊢; omega
    | cons x xs => rw [editDist_cons_cons]; simp [cost]; omega

omit [DecidableEq α] in
theorem aligns_dels : ∀ (xs : List α), Aligns (List.replicate xs.length Op.D) xs []
  | [] => .nil
  | x :: xs => by simpa [List.replicate_succ] using Aligns.del x (aligns_dels xs)

omit [DecidableEq α] in
theorem aligns_ins : ∀ (ys : List α), Aligns (List.replicate ys.length Op.I) [] ys
  | [] => .nil
  | y :: ys => by simpa [List.replicate_succ] using Aligns.ins y (aligns_ins ys)

theorem cost_replicate_D (n : Nat) : cost (List.replicate n Op.D) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, cost, ih]

theorem cost_replicate_I (n : Nat) : cost (List.replicate n Op.I) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, cost, ih]

/-- Some alignment attains `editDist`. -/
theorem exists_aligns_editDist : ∀ (a b : List α), ∃ ops, Aligns ops a b ∧ cost ops = editDist a b
  | [], ys => ⟨_, aligns_ins ys, by simp [cost_replicate_I]⟩
  | x :: xs, [] => ⟨_, aligns_dels (x :: xs), by simp [cost_replicate_D]⟩
  | x :: xs, y :: ys => by
    obtain ⟨o1, h1, c1⟩ := exists_aligns_editDist xs (y :: ys)
    obtain ⟨o2, h2, c2⟩ := exists_aligns_editDist (x :: xs) ys
    obtain ⟨o3, h3, c3⟩ := exists_aligns_editDist xs ys
    rw [editDist_cons_cons]
    by_cases hxy : x = y
    · subst hxy
      refine if hm : editDist xs ys ≤ editDist xs (x :: ys) + 1 ∧ editDist xs ys ≤ editDist (x :: xs) ys + 1
        then ⟨_, .match_ x h3, by simp [cost]; omega⟩ else ?_
      by_cases hd : editDist xs (x :: ys) ≤ editDist (x :: xs) ys
      · exact ⟨_, .del x h1, by simp [cost]; omega⟩
      · exact ⟨_, .ins x h2, by simp [cost]; omega⟩
    · by_cases hs : editDist xs ys ≤ editDist xs (y :: ys) ∧ editDist xs ys ≤ editDist (x :: xs) ys
      · exact ⟨_, .subst x y hxy h3, by simp [cost, hxy]; omega⟩
      · by_cases hd : editDist xs (y :: ys) ≤ editDist (x :: xs) ys
        · exact ⟨_, .del x h1, by simp [cost, hxy]; omega⟩
        · exact ⟨_, .ins y h2, by simp [cost, hxy]; omega⟩
termination_by a b => a.length + b.length

/-- **Specification theorem**: `editDist` is the edit distance. -/
theorem editDist_isEditDistance (a b : List α) : IsEditDistance a b (editDist a b) :=
  ⟨exists_aligns_editDist a b, fun _ h => editDist_le_cost h⟩

/-! ## Invariance under reversal and the prefix recurrence -/

omit [DecidableEq α] in
theorem Aligns.append {o₁ o₂ : List Op} {a₁ a₂ b₁ b₂ : List α}
    (h₁ : Aligns o₁ a₁ b₁) (h₂ : Aligns o₂ a₂ b₂) : Aligns (o₁ ++ o₂) (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | match_ x _ ih => exact .match_ x ih
  | subst x y hne _ ih => exact .subst x y hne ih
  | del x _ ih => exact .del x ih
  | ins y _ ih => exact .ins y ih

omit [DecidableEq α] in
theorem Aligns.reverse {ops : List Op} {a b : List α} (h : Aligns ops a b) :
    Aligns ops.reverse a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | match_ x _ ih => simpa using ih.append (.match_ x .nil)
  | subst x y hne _ ih => simpa using ih.append (.subst x y hne .nil)
  | del x _ ih => simpa using ih.append (.del x .nil)
  | ins y _ ih => simpa using ih.append (.ins y .nil)

theorem cost_append (o₁ o₂ : List Op) : cost (o₁ ++ o₂) = cost o₁ + cost o₂ := by
  induction o₁ with
  | nil => simp [cost]
  | cons o os ih => cases o <;> simp [cost, ih] <;> omega

theorem cost_reverse (ops : List Op) : cost ops.reverse = cost ops := by
  induction ops with
  | nil => rfl
  | cons o os ih => cases o <;> simp [cost_append, ih, cost] <;> omega

omit [DecidableEq α] in
theorem isEditDistance_reverse {a b : List α} {d : Nat} (h : IsEditDistance a b d) :
    IsEditDistance a.reverse b.reverse d := by
  obtain ⟨⟨ops, hops, hc⟩, hmin⟩ := h
  refine ⟨⟨ops.reverse, hops.reverse, by rw [cost_reverse, hc]⟩, fun ops' h' => ?_⟩
  have := hmin ops'.reverse (by simpa using h'.reverse)
  rwa [cost_reverse] at this

theorem editDist_reverse (a b : List α) : editDist a.reverse b.reverse = editDist a b :=
  (editDist_isEditDistance _ _).unique (isEditDistance_reverse (editDist_isEditDistance a b))

/-- The prefix ("last character") recurrence of the edit distance. -/
theorem editDist_snoc (xs ys : List α) (x y : α) :
    editDist (xs ++ [x]) (ys ++ [y]) =
      min (min (editDist xs (ys ++ [y]) + 1) (editDist (xs ++ [x]) ys + 1))
        (editDist xs ys + if x = y then 0 else 1) := by
  rw [← editDist_reverse, List.reverse_append, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append]
  rw [editDist_cons_cons]
  rw [← editDist_reverse xs (ys ++ [y]), ← editDist_reverse (xs ++ [x]) ys, ← editDist_reverse xs ys]
  simp

/-! ## The DP matrix of two sequences -/

/-- `dpMat a b i j` is the edit distance of the prefixes `a[0..i)` and `b[0..j)`. -/
def dpMat (a b : List α) (i j : Nat) : Nat := editDist (a.take i) (b.take j)

theorem dpMat_zero_left (a b : List α) (j : Nat) (hj : j ≤ b.length) : dpMat a b 0 j = j := by
  simp [dpMat, hj]

theorem dpMat_zero_right (a b : List α) (i : Nat) (hi : i ≤ a.length) : dpMat a b i 0 = i := by
  simp [dpMat, hi]

/-- The DP recurrence on prefixes. -/
theorem dpMat_succ_succ (a b : List α) (i j : Nat) (hi : i < a.length) (hj : j < b.length) :
    dpMat a b (i + 1) (j + 1) =
      min (min (dpMat a b i (j + 1) + 1) (dpMat a b (i + 1) j + 1))
        (dpMat a b i j + if a[i] = b[j] then 0 else 1) := by
  simp only [dpMat]
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj, editDist_snoc]

theorem editDist_le_add (xs ys : List α) : editDist xs ys ≤ xs.length + ys.length := by
  have h := editDist_le_cost ((aligns_dels xs).append (aligns_ins ys))
  simp [cost_append, cost_replicate_D, cost_replicate_I] at h; exact h

theorem dpMat_le (a b : List α) (i j : Nat) : dpMat a b i j ≤ i + j := by
  have := editDist_le_add (a.take i) (b.take j); simp [dpMat] at *; omega

theorem dpMat_full (a b : List α) : dpMat a b a.length b.length = editDist a b := by
  simp [dpMat]

end LeanHPC.Spec
