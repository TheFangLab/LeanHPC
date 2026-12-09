/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the rolling-array edit distance kernel

* `editDP_run`: the Core IR function `editDP` terminates without runtime error
  and returns `editDist a b` (the minimum alignment cost, see
  `Spec.editDist_isEditDistance`).
* `editDP_C`: the same holds for the compiled MiniC function, i.e. the C code
  emitted by `lhpc` (via `Compiler.compileFunc_correct`).

Proof method: symbolic execution of the loop bodies by `simp` and loop
invariants (`IR.exec_for0`).  The invariant of the inner loop states that the
row buffer holds column `j+1` of the DP matrix above the current position and
column `j` below it, and that `diag` holds the old value of the current cell.
-/
import LeanHPC.Kernels.DP.Kernel
import LeanHPC.IR.Logic
import LeanHPC.Spec.EditDistance
import LeanHPC.Compiler.FuncCorrect

namespace LeanHPC.Kernels.DP

open IR Spec

/-- A byte string as a `uint8_t` buffer. -/
def bytes (a : List (BitVec 8)) : Buf := Buf.ofList .u8 (a.map .u8)

/-- Arguments of `lhpc_edit_dp(a, |a|, b, |b|, row)`. -/
def editArgs (a b : List (BitVec 8)) (R : Buf) : List Arg :=
  [.array (bytes a), .scalar (.u64 (BitVec.ofNat 64 a.length)), .array (bytes b),
   .scalar (.u64 (BitVec.ofNat 64 b.length)), .array R]

local notation "N64" => (18446744073709551616 : Nat)

section
variable (a b : List (BitVec 8)) (rs : Nat)

/-- Invariant of the initialisation loop (before iteration `k`). -/
def initInv (k : Nat) (st : State) : Prop :=
  st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧
  st.locals "n" = some (.u64 (BitVec.ofNat 64 b.length)) ∧
  st.arrs "a" = some (bytes a) ∧ st.arrs "b" = some (bytes b) ∧
  ∃ R : Buf, st.arrs "row" = some R ∧ R.elt = .u64 ∧ R.size = rs ∧
    ∀ i < k, R.data i = some (.u64 (BitVec.ofNat 64 i))

/-- Invariant of the outer loop (before processing `b[j]`): the row holds
column `j` of the DP matrix. -/
def outerInv (j : Nat) (st : State) : Prop :=
  st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧
  st.arrs "a" = some (bytes a) ∧ st.arrs "b" = some (bytes b) ∧
  ∃ R : Buf, st.arrs "row" = some R ∧ R.elt = .u64 ∧ R.size = rs ∧
    ∀ i ≤ a.length, R.data i = some (.u64 (BitVec.ofNat 64 (dpMat a b i j)))

/-- Invariant of the inner loop (column `j`, before row `k`). -/
def innerInv (j k : Nat) (st : State) : Prop :=
  st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧
  st.locals "j" = some (.u64 (BitVec.ofNat 64 j)) ∧
  st.locals "diag" = some (.u64 (BitVec.ofNat 64 (dpMat a b k j))) ∧
  st.arrs "a" = some (bytes a) ∧ st.arrs "b" = some (bytes b) ∧
  ∃ R : Buf, st.arrs "row" = some R ∧ R.elt = .u64 ∧ R.size = rs ∧
    ∀ i ≤ a.length,
      R.data i = some (.u64 (BitVec.ofNat 64 (if i ≤ k then dpMat a b i (j + 1) else dpMat a b i j)))

end

set_option linter.unusedSimpArgs false

theorem inner_step (a b : List (BitVec 8)) (rs j k : Nat) (st : State) (hk : k < a.length)
    (hj : j < b.length) (hrs : a.length + 1 ≤ rs) (hb : a.length + b.length + 2 < 2 ^ 64)
    (hinv : innerInv a b rs j k st) :
    ∃ st', exec body_inner (st.setLocal "i" (.u64 (BitVec.ofNat 64 k))) = some st' ∧
      innerInv a b rs j (k + 1) st' := by
  obtain ⟨hm, hjv, hd, ha, hbb, R, hR, hRe, hRs, hRd⟩ := hinv
  have hk1 := hRd (k + 1) (by omega)
  have hk0 := hRd k (by omega)
  simp only [show ¬ (k + 1 ≤ k) from by omega, ite_false, Nat.le_refl, ite_true] at hk1 hk0
  have e1 : (k + 1) % N64 = k + 1 := Nat.mod_eq_of_lt (by omega)
  have e0 : k % N64 = k := Nat.mod_eq_of_lt (by omega)
  have l1 : k + 1 < R.size := by omega
  have l0 : k < R.size := by omega
  have ja : j % N64 = j := Nat.mod_eq_of_lt (by omega)
  have b00 := dpMat_le a b k j
  have b01 := dpMat_le a b k (j + 1)
  have b10 := dpMat_le a b (k + 1) j
  have c00 : dpMat a b k j < N64 := by omega
  have c00' : dpMat a b k j + 1 < N64 := by omega
  have c01 : dpMat a b k (j + 1) + 1 < N64 := by omega
  have c10 : dpMat a b (k + 1) j + 1 < N64 := by omega
  have cd : dpMat a b k j + (if a[k] = b[j] then 0 else 1) < N64 := by split <;> omega
  have cm : min (dpMat a b (k + 1) j + 1) (dpMat a b k j + if a[k] = b[j] then 0 else 1) < N64 := by
    split <;> omega
  have hcell : min (dpMat a b k (j + 1) + 1) (min (dpMat a b (k + 1) j + 1)
      (dpMat a b k j + if a[k] = b[j] then 0 else 1)) = dpMat a b (k + 1) (j + 1) := by
    rw [dpMat_succ_succ a b k j hk hj]; split <;> omega
  simp [cd, cm, hcell, e1, e0, l1, l0, ja, hRe, bytes, Buf.ofList, hk, hj, body_inner, minE,
    eval_load_eq, eval_select_eq, exec_store_eq, hm, hjv, hd, ha, hbb, hR, hk1, hk0, evalBin, binBV,
    BinOp.isCmp, arithBV, cmpBV, ite_ofNat64, ite_lt_iff', ofNat64_ult, c00, c00', c01, c10,
    innerInv, Val.ty, evalCast, ofNat64_add, Val.ofNat, Bool.toNat]
  refine ⟨hRs, fun i hi => ?_⟩
  by_cases hik : i = k + 1
  · simp [hik]
  · simp [hik, hRd i hi, show (i ≤ k + 1) ↔ (i ≤ k) by omega]

theorem inner_loop (a b : List (BitVec 8)) (rs j : Nat) (hj : j < b.length)
    (hrs : a.length + 1 ≤ rs) (hb : a.length + b.length + 2 < 2 ^ 64) (S : State)
    (h0 : innerInv a b rs j 0 S) :
    ∃ S', exec (.loop "i" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "m") body_inner) S = some S' ∧
      innerInv a b rs j a.length S' := by
  obtain ⟨S', hI, hx⟩ := exec_for0 (Inv := innerInv a b rs j) (n := a.length) (st := S) (i := "i")
    (hi := .var "m") (body := body_inner) (by omega)
    (by simpa using h0.1) (fun k st hk hinv => inner_step a b rs j k st hk hj hrs hb hinv) h0
  refine ⟨_, hx, ?_⟩
  simpa [innerInv] using hI

theorem outer_step (a b : List (BitVec 8)) (rs j : Nat) (st : State) (hj : j < b.length)
    (hrs : a.length + 1 ≤ rs) (hb : a.length + b.length + 2 < 2 ^ 64)
    (hinv : outerInv a b rs j st) :
    ∃ st', exec body_outer (st.setLocal "j" (.u64 (BitVec.ofNat 64 j))) = some st' ∧
      outerInv a b rs (j + 1) st' := by
  obtain ⟨hm, ha, hbb, R, hR, hRe, hRs, hRd⟩ := hinv
  have hr0 := hRd 0 (by omega)
  rw [dpMat_zero_left a b j (by omega)] at hr0
  have l0 : 0 < R.size := by omega
  have ja : j % N64 = j := Nat.mod_eq_of_lt (by omega)
  have ja1 : (j + 1) % N64 = j + 1 := Nat.mod_eq_of_lt (by omega)
  have e : body_outer = .seq ("diag" ::= .load "row" (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.store "row" (.lit (.u64 (BitVec.ofNat 64 0))) (.bin .add (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.loop "i" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "m") body_inner)) := rfl
  let st0 := st.setLocal "j" (.u64 (BitVec.ofNat 64 j))
  let st1 := st0.setLocal "diag" (.u64 (BitVec.ofNat 64 j))
  let st2 := st1.setArr "row" (R.write 0 (.u64 (BitVec.ofNat 64 (j + 1))))
  have h1 : exec ("diag" ::= .load "row" (.lit (.u64 (BitVec.ofNat 64 0)))) st0 = some st1 := by
    simp [st0, st1, eval_load_eq, hR, l0, hr0]
  have h2 : exec (.store "row" (.lit (.u64 (BitVec.ofNat 64 0)))
      (.bin .add (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))) st1 = some st2 := by
    simp [st1, st2, st0, exec_store_eq, hR, l0, evalBin, binBV, BinOp.isCmp, arithBV, Val.ty, hRe]
  have hI0 : innerInv a b rs j 0 st2 := by
    refine ⟨by simp [st2, st1, st0, hm], by simp [st2, st1, st0], ?_, by simp [st2, st1, st0, ha],
      by simp [st2, st1, st0, hbb], R.write 0 (.u64 (BitVec.ofNat 64 (j + 1))), by simp [st2], by simp [hRe],
      by simp [hRs], fun i hi => ?_⟩
    · simp [st2, st1, st0, dpMat_zero_left a b j (by omega)]
    · by_cases h : i = 0
      · subst h; simp [dpMat_zero_left a b (j + 1) (by omega)]
      · simp [h, hRd i hi, show ¬ i ≤ 0 by omega]
  obtain ⟨S', hx, hI⟩ := inner_loop a b rs j hj hrs hb st2 hI0
  refine ⟨S', ?_, ?_⟩
  · rw [e, exec_seq, h1, Option.bind_some, exec_seq, h2, Option.bind_some, hx]
  · obtain ⟨hm', _, _, ha', hbb', R', hR', hRe', hRs', hRd'⟩ := hI
    exact ⟨hm', ha', hbb', R', hR', hRe', hRs', fun i hi => by simpa [hi] using hRd' i hi⟩

theorem init_step (a b : List (BitVec 8)) (rs k : Nat) (st : State) (hk : k < a.length + 1)
    (hrs : a.length + 1 ≤ rs) (hb : a.length + b.length + 2 < 2 ^ 64)
    (hinv : initInv a b rs k st) :
    ∃ st', exec (.store "row" (.var "i") (.var "i")) (st.setLocal "i" (.u64 (BitVec.ofNat 64 k))) = some st' ∧
      initInv a b rs (k + 1) st' := by
  obtain ⟨hm, hn, ha, hbb, R, hR, hRe, hRs, hRd⟩ := hinv
  have e0 : k % N64 = k := Nat.mod_eq_of_lt (by omega)
  have l0 : k < R.size := by omega
  simp [exec_store_eq, hR, e0, l0, Val.ty, hRe, initInv, hm, hn, ha, hbb]
  refine ⟨hRs, fun i hi => ?_⟩
  by_cases h : i = k
  · simp [h]
  · simp [h, hRd i (by omega)]

/-- **Kernel correctness (IR level).** -/
theorem editDP_run (a b : List (BitVec 8)) (R : Buf) (hRe : R.elt = .u64)
    (hRs : a.length + 1 ≤ R.size) (hb : a.length + b.length + 2 < 2 ^ 64) :
    ∃ st', editDP.run (editArgs a b R) = some (.u64 (BitVec.ofNat 64 (editDist a b)), st') := by
  have hm64 : a.length % N64 = a.length := Nat.mod_eq_of_lt (by omega)
  have hn64 : b.length % N64 = b.length := Nat.mod_eq_of_lt (by omega)
  obtain ⟨S0, hS0, hI0⟩ : ∃ S0, initState editDP.params (editArgs a b R) = some S0 ∧
      initInv a b R.size 0 S0 := by
    simp [initState, editDP, DSL.fn, DSL.arr, DSL.arrMut, DSL.scalar, editArgs, argOK, bytes, Buf.ofList,
      hRe, Val.ty, initInv, List.lookup]
  have e : editDP.body = .seq (.loop "i" (.lit (.u64 (BitVec.ofNat 64 0)))
      (.bin .add (.var "m") (.lit (.u64 (BitVec.ofNat 64 1)))) (.store "row" (.var "i") (.var "i")))
      (.loop "j" (.lit (.u64 (BitVec.ofNat 64 0))) (.var "n") body_outer) := rfl
  -- initialisation loop
  obtain ⟨S1, hI1, hx1⟩ := exec_for0 (Inv := initInv a b R.size) (n := a.length + 1) (st := S0)
    (i := "i") (hi := .bin .add (.var "m") (.lit (.u64 (BitVec.ofNat 64 1))))
    (body := .store "row" (.var "i") (.var "i")) (by omega)
    (by simp [hI0.1, evalBin, binBV, BinOp.isCmp, arithBV])
    (fun k st hk hinv => init_step a b R.size k st hk hRs hb hinv) hI0
  obtain ⟨hm1, hn1, ha1, hb1, R1, hR1, hRe1, hRs1, hRd1⟩ := hI1
  have hO0 : outerInv a b R.size 0 (S1.setLocal "i" (.u64 (BitVec.ofNat 64 (a.length + 1)))) :=
    ⟨by simpa using hm1, by simpa using ha1, by simpa using hb1, R1, by simpa using hR1, hRe1, hRs1,
      fun i hi => by rw [hRd1 i (by omega), dpMat_zero_right a b i hi]⟩
  -- main loop
  obtain ⟨S2, hI2, hx2⟩ := exec_for0 (Inv := outerInv a b R.size) (n := b.length)
    (st := S1.setLocal "i" (.u64 (BitVec.ofNat 64 (a.length + 1))))
    (i := "j") (hi := .var "n") (body := body_outer) (by omega) (by simpa using hn1)
    (fun k st hk hinv => outer_step a b R.size k st hk hRs hb hinv) hO0
  obtain ⟨hm2, _, _, R2, hR2, _, hRs2, hRd2⟩ := hI2
  have hfin := hRd2 a.length (Nat.le_refl _)
  rw [dpMat_full] at hfin
  have l2 : a.length < R2.size := by omega
  refine ⟨S2.setLocal "j" (.u64 (BitVec.ofNat 64 b.length)), ?_⟩
  simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, e, exec_seq, hx1, hx2]
  simp [editDP, DSL.fn, eval_load_eq, hR2, hm2, hm64, l2, hfin]

/-- Arguments are well typed when the workspace is. -/
theorem editArgs_WT (a b : List (BitVec 8)) (R : Buf) (hR : (Arg.array R).WT) :
    ∀ x ∈ editArgs a b R, x.WT := by
  have hbytes : ∀ s : List (BitVec 8), (Arg.array (bytes s)).WT := by
    intro s i v _ hv
    simp only [bytes, Buf.ofList, List.getElem?_map] at hv
    rcases hs : s[i]? with _ | x <;> simp [hs] at hv
    subst hv; simp [Val.ty, bytes, Buf.ofList]
  intro x hx
  simp only [editArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hbytes a
  · trivial
  · exact hbytes b
  · trivial
  · exact hR

/-- **Kernel correctness (C level).**  For the MiniC function `cf` produced by the
verified compiler (and printed by `lhpc` into `lhpc_dp.c`), a call
`lhpc_edit_dp(a, |a|, b, |b|, row)` with a well-typed workspace of at least
`|a|+1` cells terminates without undefined behaviour and returns the edit
distance of `a` and `b`. -/
theorem editDP_C (cf : C.CFunc) (hc : Compiler.compileFunc editDP = some cf)
    (a b : List (BitVec 8)) (R : Buf) (hRe : R.elt = .u64) (hRwt : (Arg.array R).WT)
    (hRs : a.length + 1 ≤ R.size) (hb : a.length + b.length + 2 < 2 ^ 64) :
    ∃ mem', cf.Run (Compiler.argsC (editArgs a b R)) (Compiler.memC (editArgs a b R))
      (.ulong, (editDist a b : Int)) mem' := by
  obtain ⟨st', hrun⟩ := editDP_run a b R hRe hRs hb
  obtain ⟨mem', hR, _⟩ := Compiler.compileFunc_correct editDP cf hc _ (editArgs_WT a b R hRwt) _ _ hrun
  have hd := editDist_le_add a b
  have : (BitVec.ofNat 64 (editDist a b)).toNat = editDist a b := by
    simp [Nat.mod_eq_of_lt (show editDist a b < 2 ^ 64 by omega)]
  refine ⟨mem', ?_⟩
  simpa [Val.toNat, this, Compiler.tyC, Compiler.cty, editDP, DSL.fn] using hR

end LeanHPC.Kernels.DP

namespace LeanHPC.Kernels.DP

/-- The verified compiler accepts the kernel (checked by kernel reduction). -/
theorem editDP_compiles : (Compiler.compileFunc editDP).isSome = true := by decide

end LeanHPC.Kernels.DP
