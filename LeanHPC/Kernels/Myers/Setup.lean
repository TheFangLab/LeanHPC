/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the Myers kernel: building the match table

`peq_correct`: after `peqStmt`, the `peq` buffer satisfies `PeqOK`.
-/
import LeanHPC.Kernels.Myers.Column

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec

/-- What the table-building phase needs from the state, and keeps. -/
def SFrame (a : List (BitVec 8)) (nb : Nat) (st : State) : Prop :=
  st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) ∧
  st.locals "nb" = some (.u64 (BitVec.ofNat 64 nb)) ∧
  st.arrs "a" = some (DP.bytes a)

/-- Zeroing loop invariant. -/
def ZInv (sz : Nat) (t : Nat) (st : State) : Prop :=
  ∃ P : Buf, st.arrs "peq" = some P ∧ P.elt = .u64 ∧ P.size = sz ∧ ∀ t' < t, P.data t' = some (.u64 0)

/-- Filling loop invariant (before position `i`). -/
def FInv (a : List (BitVec 8)) (nb sz : Nat) (i : Nat) (st : State) : Prop :=
  ∃ P : Buf, st.arrs "peq" = some P ∧ P.elt = .u64 ∧ P.size = sz ∧
    ∀ c < 256, ∀ k < nb, ∃ x, P.data (c * nb + k) = some (.u64 x) ∧
      ∀ t < 64, x.getLsbD t = decide (64 * k + t < i ∧ (a[64 * k + t]?).map BitVec.toNat = some c)

theorem zero_step (sz t : Nat) (hsz : t < sz) (ht : t < 2 ^ 64) (st : State) (h : ZInv sz t st) :
    ∃ st', exec (.store "peq" (.var "t") (.lit (.u64 (BitVec.ofNat 64 0))))
        (st.setLocal "t" (.u64 (BitVec.ofNat 64 t))) = some st' ∧
      ZInv sz (t + 1) st' ∧ (∀ y, st'.locals y = (st.setLocal "t" (.u64 (BitVec.ofNat 64 t))).locals y) ∧
      (∀ y, y ≠ "peq" → st'.arrs y = st.arrs y) := by
  obtain ⟨P, hP, hPe, hPs, hPd⟩ := h
  have et : (BitVec.ofNat 64 t).toNat = t := by simp [Nat.mod_eq_of_lt ht]
  refine ⟨_, exec_store_of (buf := P) (iv := BitVec.ofNat 64 t) (v := .u64 (BitVec.ofNat 64 0))
    (by simp [hP]) (by simp) (by simp) (by rw [et]; omega) (by simp [Val.ty, hPe]), ?_, fun y => rfl,
    fun y hy => by simp [hy]⟩
  rw [et]
  refine ⟨P.write t (.u64 (BitVec.ofNat 64 0)), by simp, by simp [hPe], by simp [hPs], fun t' ht' => ?_⟩
  by_cases h : t' = t
  · subst h; simp
  · simp [h, hPd t' (by omega)]

/-- The index computed by the kernel. -/
theorem idx_val (c nb i : Nat) (hc : c < 256) (hi : i / 64 < nb) (hnb : 256 * nb < 2 ^ 63) (hi64 : i < 2 ^ 64) :
    BitVec.ofNat 64 c * BitVec.ofNat 64 nb + (BitVec.ofNat 64 i >>> 6) =
      BitVec.ofNat 64 (c * nb + i / 64) := by
  have h1 := idx_lt hc hi
  apply BitVec.eq_of_toNat_eq
  have hcn : c * nb < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show nb < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hcn, Nat.mod_eq_of_lt hi64]

/-- The body of the filling loop. -/
def fillBody : Stmt :=
  .seq ("idx" ::= .bin .add (.bin .mul (.cast .u64 (.load "a" (.var "i"))) (.var "nb"))
          (.bin .shr (.var "i") (.lit (.u64 (BitVec.ofNat 64 6)))))
    (.store "peq" (.var "idx") (.bin .bor (.load "peq" (.var "idx"))
      (.bin .shl (.lit (.u64 (BitVec.ofNat 64 1))) (.bin .band (.var "i") (.lit (.u64 (BitVec.ofNat 64 63)))))))

theorem fill_step (a : List (BitVec 8)) (nb sz : Nat) (hsz : 256 * nb ≤ sz) (hnb : 256 * nb < 2 ^ 63)
    (hnbm : a.length ≤ 64 * nb) (hm : a.length < 2 ^ 60) (i : Nat) (hi : i < a.length) (st : State)
    (hS : SFrame a nb st) (h : FInv a nb sz i st) :
    ∃ st', exec fillBody (st.setLocal "i" (.u64 (BitVec.ofNat 64 i))) = some st' ∧ FInv a nb sz (i + 1) st' ∧
      (∀ y, y ≠ "i" → y ≠ "idx" → st'.locals y = st.locals y) ∧ (∀ y, y ≠ "peq" → st'.arrs y = st.arrs y) := by
  obtain ⟨hSm, hSnb, hSa⟩ := hS
  obtain ⟨P, hP, hPe, hPs, hPd⟩ := h
  have hc : a[i].toNat < 256 := a[i].isLt
  have hk : i / 64 < nb := by omega
  have hidx := idx_lt hc hk
  obtain ⟨x0, hx0, hbits⟩ := hPd _ hc _ hk
  have ei : i % 18446744073709551616 = i := Nat.mod_eq_of_lt (by omega)
  have eidx : (BitVec.ofNat 64 (a[i].toNat * nb + i / 64)).toNat = a[i].toNat * nb + i / 64 := by
    simp [Nat.mod_eq_of_lt (show a[i].toNat * nb + i / 64 < 2 ^ 64 by omega)]
  let s0 := st.setLocal "i" (.u64 (BitVec.ofNat 64 i))
  let s1 := s0.setLocal "idx" (.u64 (BitVec.ofNat 64 (a[i].toNat * nb + i / 64)))
  let mask := BitVec.ofNat 64 1 <<< (i % 64)
  have E1 : exec ("idx" ::= .bin .add (.bin .mul (.cast .u64 (.load "a" (.var "i"))) (.var "nb"))
      (.bin .shr (.var "i") (.lit (.u64 (BitVec.ofNat 64 6))))) s0 = some s1 := by
    apply exec_assign_of
    simp only [s0, eval_bin, eval_cast, eval_load_eq, eval_var, eval_lit, State.setLocal_locals,
      State.setLocal_arrs, String.reduceEq, ite_true, ite_false, hSa, hSnb, Option.bind_some, Option.map_some,
      DP.bytes, Buf.ofList, BitVec.toNat_ofNat, ei, List.length_map, hi, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, evalCast, Val.ofNat, Val.toNat, evalBin, binBV,
      BinOp.isCmp, arithBV, Bool.false_eq_true]
    simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceLT, ite_true, Option.map_some, Option.bind_some, evalBin,
      binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, ite_false]
    rw [idx_val _ _ _ hc hk hnb (by omega)]
  have hmask : (BitVec.ofNat 64 i &&& BitVec.ofNat 64 63).toNat = i % 64 := toNat_and63 i (by omega)
  have E2 : exec (.store "peq" (.var "idx") (.bin .bor (.load "peq" (.var "idx"))
      (.bin .shl (.lit (.u64 (BitVec.ofNat 64 1))) (.bin .band (.var "i") (.lit (.u64 (BitVec.ofNat 64 63)))))))
      s1 = some (s1.setArr "peq" (P.write (a[i].toNat * nb + i / 64) (.u64 (x0 ||| mask)))) := by
    rw [← eidx]
    apply exec_store_of (buf := P)
    · simp [s1, s0, hP]
    · simp [s1]
    · simp only [s1, s0, eval_bin, eval_load_eq, eval_var, eval_lit, State.setLocal_locals, State.setLocal_arrs,
        String.reduceEq, ite_true, ite_false, hP, eidx, Option.bind_some, Option.map_some,
        show a[i].toNat * nb + i / 64 < P.size by omega, hx0, evalBin, binBV, BinOp.isCmp, arithBV,
        Bool.false_eq_true, hmask, show i % 64 < 64 by omega]
      rfl
    · rw [eidx]; omega
    · simp [Val.ty, hPe]
  refine ⟨_, by show exec (.seq _ _) s0 = _; rw [exec_seq_of E1, E2], ?_, ?_, ?_⟩
  · refine ⟨P.write (a[i].toNat * nb + i / 64) (.u64 (x0 ||| mask)), by simp, by simp [hPe], by simp [hPs],
      fun c hc' k hk' => ?_⟩
    by_cases hck : c * nb + k = a[i].toNat * nb + i / 64
    · obtain ⟨rfl, rfl⟩ := idx_inj hk' hk hck
      refine ⟨x0 ||| mask, by simp, fun t ht => ?_⟩
      rw [BitVec.getLsbD_or, hbits t ht, getLsbD_one_shl _ _ (by omega) ht]
      by_cases htt : t = i % 64
      · subst htt
        have : 64 * (i / 64) + i % 64 = i := by omega
        simp [this, List.getElem?_eq_getElem hi]
      · have : 64 * (i / 64) + t ≠ i := by omega
        simp only [htt, decide_false, Bool.or_false]
        congr 1; apply propext; constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · obtain ⟨x, hx, hxb⟩ := hPd c hc' k hk'
      refine ⟨x, by simp [hck, hx], fun t ht => ?_⟩
      rw [hxb t ht]
      congr 1; apply propext; constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_ge (64 * k + t) i with hlt | hge
        · exact hlt
        exfalso
        have he : 64 * k + t = i := by omega
        have hk2 : k = i / 64 := by omega
        subst hk2
        rw [he, List.getElem?_eq_getElem hi] at h2
        simp at h2
        exact hck (by rw [h2])
  · intro y hy1 hy2; simp [s1, s0, hy1, hy2]
  · intro y hy; simp [s1, s0, hy]

end LeanHPC.Kernels.Myers
