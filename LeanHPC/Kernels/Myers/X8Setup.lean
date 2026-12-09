/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the lane-parallel Myers kernel: the interleaved match table

`x8peq_phase`: after `x8PeqStmt`, the `peq` buffer satisfies `PeqX`.
-/
import LeanHPC.Kernels.Myers.X8Column
import LeanHPC.Kernels.Myers.Setup

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

/-- Number of positions of lane `l'` already entered when the fill is at lane `l`, position `i`. -/
def fbound (m l i l' : Nat) : Nat := if l' < l then m else if l' = l then i else 0

/-- Filling loop invariant. -/
def XFInv (a : List (BitVec 8)) (m nb sz l i : Nat) (st : State) : Prop :=
  ∃ P : Buf, st.arrs "peq" = some P ∧ P.elt = .u64 ∧ P.size = sz ∧
    ∀ c < 256, ∀ k < nb, ∀ l' < 8, ∃ x, P.data (8 * (c * nb + k) + l') = some (.u64 x) ∧
      ∀ t < 64, x.getLsbD t =
        decide (64 * k + t < fbound m l i l' ∧ ((lane a m l')[64 * k + t]?).map BitVec.toNat = some c)

theorem x_orv {st : State} {e₁ e₂ : Expr} {x y : BitVec 64} (h₁ : eval st e₁ = some (.u64 x))
    (h₂ : eval st e₂ = some (.u64 y)) : eval st (.bin .bor e₁ e₂) = some (.u64 (x ||| y)) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, arithBV]

theorem x_mask {st : State} {i : Nat} (hi : st.locals "i" = some (N64 i)) (hi64 : i < 2 ^ 64) :
    eval st (.bin .shl (.lit (N64 1)) (.bin .band (.var "i") (.lit (N64 63)))) =
      some (.u64 (BitVec.ofNat 64 1 <<< (i % 64))) := by
  have hmask : (BitVec.ofNat 64 i &&& BitVec.ofNat 64 63).toNat = i % 64 := toNat_and63 i hi64
  simp only [eval_bin, eval_lit, eval_var, hi, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
    Bool.false_eq_true, ite_false, hmask, show i % 64 < 64 by omega, ite_true, Option.map_some]

theorem lane_get? {a : List (BitVec 8)} {m l i : Nat} (ha : a.length = 8 * m) (hl : l < 8) (hi : i < m) :
    (lane a m l)[i]? = some (a[l * m + i]'(by
      have : l * m + m ≤ 8 * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
      omega)) := by
  rw [List.getElem?_eq_getElem (by rw [lane_length ha hl]; exact hi), lane_getElem]

/-- The body of the filling loop. -/
def fillX : Stmt := DSL.block [
  "idx" ::= ((DSL.cast .u64 (DSL.ld "a" (DSL.v "lm" + DSL.v "i")) * DSL.v "nb" + (DSL.v "i" >>> 6)) <<< 3) + DSL.v "l",
  DSL.st "peq" (DSL.v "idx") (DSL.ld "peq" (DSL.v "idx") ||| (1 <<< (DSL.v "i" &&& 63)))
]

theorem fillX_step {a : List (BitVec 8)} {m nb sz : Nat} (ha : a.length = 8 * m) (hm : m < 2 ^ 56)
    (hnb : nb = (m - 1) / 64 + 1) (hsz : 2048 * nb ≤ sz) (l i : Nat) (hl : l < 8) (hi : i < m) (st : State)
    (hSm : st.locals "nb" = some (N64 nb)) (hSl : st.locals "l" = some (N64 l))
    (hSlm : st.locals "lm" = some (N64 (l * m))) (hSa : st.arrs "a" = some (DP.bytes a))
    (h : XFInv a m nb sz l i st) :
    ∃ st', exec fillX (st.setLocal "i" (N64 i)) = some st' ∧ XFInv a m nb sz l (i + 1) st' ∧
      (∀ y, y ≠ "i" → y ≠ "idx" → st'.locals y = st.locals y) ∧ (∀ y, y ≠ "peq" → st'.arrs y = st.arrs y) := by
  obtain ⟨P, hP, hPe, hPs, hPd⟩ := h
  have hlm : l * m + m ≤ 8 * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
  have hp : l * m + i < a.length := by omega
  let c := (a[l * m + i]'hp).toNat
  have hc : c < 256 := (a[l * m + i]'hp).isLt
  have hk : i / 64 < nb := by omega
  have hidx0 := idx_lt hc hk
  have hidx : 8 * (c * nb + i / 64) + l < sz := by omega
  obtain ⟨x0, hx0, hbits⟩ := hPd _ hc _ hk l hl
  let s0 := st.setLocal "i" (N64 i)
  let s1 := s0.setLocal "idx" (N64 (8 * (c * nb + i / 64) + l))
  let mask := BitVec.ofNat 64 1 <<< (i % 64)
  have E1 : exec ("idx" ::= ((DSL.cast .u64 (DSL.ld "a" (DSL.v "lm" + DSL.v "i")) * DSL.v "nb" + (DSL.v "i" >>> 6))
      <<< 3) + DSL.v "l") s0 = some s1 := by
    apply exec_assign_of
    have h1 := x_byte (st := s0) (arr := "a") (show s0.arrs "a" = some (DP.bytes a) by simp [s0, hSa])
      (ev_add (x_var (show s0.locals "lm" = some (N64 (l * m)) by simp [s0, hSlm]))
        (x_var (show s0.locals "i" = some (N64 i) by simp [s0]))) hp (by omega)
    have h2 := ev_add (ev_mul h1 (x_var (show s0.locals "nb" = some (N64 nb) by simp [s0, hSm])))
      (ev_shr (x_var (show s0.locals "i" = some (N64 i) by simp [s0])) (s := 6) (by decide) (by omega))
    have h3 := ev_add (ev_shl h2 (s := 3) (by decide)) (x_var (show s0.locals "l" = some (N64 l) by simp [s0, hSl]))
    rw [show (c * nb + i / 2 ^ 6) * 2 ^ 3 + l = 8 * (c * nb + i / 64) + l by omega] at h3
    exact h3
  have E2 : exec (DSL.st "peq" (DSL.v "idx") (DSL.ld "peq" (DSL.v "idx") ||| (1 <<< (DSL.v "i" &&& 63)))) s1 =
      some (s1.setArr "peq" (P.write (8 * (c * nb + i / 64) + l) (.u64 (x0 ||| mask)))) := by
    have hv1 : s1.locals "idx" = some (N64 (8 * (c * nb + i / 64) + l)) := by simp [s1]
    exact x_store (by simp [s1, s0, hP]) (x_var hv1)
      (x_orv (x_load (by simp [s1, s0, hP]) (x_var hv1) (by omega) (by omega) hx0)
        (x_mask (by simp [s1, s0]) (by omega)))
      (by omega) (by omega) (by simp [Val.ty, hPe])
  refine ⟨_, by simp only [fillX, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]; rw [exec_seq_of E1, E2], ?_, ?_, ?_⟩
  · have hli := lane_get? ha hl hi
    refine ⟨P.write (8 * (c * nb + i / 64) + l) (.u64 (x0 ||| mask)), by simp, by simp [hPe], by simp [hPs],
      fun c' hc' k hk' l' hl' => ?_⟩
    by_cases hck : 8 * (c' * nb + k) + l' = 8 * (c * nb + i / 64) + l
    · have hll : l' = l := by omega
      have hck' : c' * nb + k = c * nb + i / 64 := by omega
      obtain ⟨rfl, rfl⟩ := idx_inj hk' hk hck'
      subst hll
      refine ⟨x0 ||| mask, by simp, fun t ht => ?_⟩
      rw [BitVec.getLsbD_or, hbits t ht, getLsbD_one_shl _ _ (by omega) ht]
      simp only [fbound, Nat.lt_irrefl, ite_false, ite_true]
      by_cases htt : t = i % 64
      · subst htt
        have : 64 * (i / 64) + i % 64 = i := by omega
        simp [this, hli, c]
      · have : 64 * (i / 64) + t ≠ i := by omega
        simp only [htt, decide_false, Bool.or_false]
        congr 1; apply propext; constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · obtain ⟨x, hx, hxb⟩ := hPd c' hc' k hk' l' hl'
      refine ⟨x, by simp [hck, hx], fun t ht => ?_⟩
      rw [hxb t ht]
      congr 1; apply propext
      by_cases hll : l' = l
      · subst hll
        simp only [fbound, Nat.lt_irrefl, ite_false, ite_true]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge (64 * k + t) i with hlt | hge
          · exact hlt
          exfalso
          have he : 64 * k + t = i := by omega
          have hk2 : k = i / 64 := by omega
          subst hk2
          rw [he, hli] at h2
          simp at h2
          exact hck (by rw [← h2])
      · have e : fbound m l (i + 1) l' = fbound m l i l' := by simp [fbound, hll]
        rw [e]
  · intro y hy1 hy2; simp [s1, s0, hy1, hy2]
  · intro y hy; simp [s1, s0, hy]

theorem fbound_next (m l l' : Nat) : fbound m l m l' = fbound m (l + 1) 0 l' := by
  simp only [fbound]; repeat' split
  all_goals omega

/-- The table-building phase. -/
theorem x8peq_phase {a : List (BitVec 8)} {m nb sz : Nat} (ha : a.length = 8 * m) (hm0 : 0 < m)
    (hm : m < 2 ^ 56) (hnb : nb = (m - 1) / 64 + 1) (hsz : 2048 * nb ≤ sz) (st : State)
    (hSm : st.locals "m" = some (N64 m)) (hSnb : st.locals "nb" = some (N64 nb))
    (hSa : st.arrs "a" = some (DP.bytes a)) (P0 : Buf) (hP0 : st.arrs "peq" = some P0) (hP0e : P0.elt = .u64)
    (hP0s : P0.size = sz) :
    ∃ st', exec x8PeqStmt st = some st' ∧ (∃ P, st'.arrs "peq" = some P ∧ P.size = sz ∧ PeqX a m nb P) ∧
      (∀ y, y ∉ ["t", "l", "lm", "i", "idx"] → st'.locals y = st.locals y) ∧
      (∀ y, y ≠ "peq" → st'.arrs y = st.arrs y) := by
  have hnb2 : 2048 * nb < 2 ^ 62 := by omega
  -- zeroing loop
  let ZI := fun t (s : State) => ZInv sz t s ∧ (∀ y, y ≠ "t" → s.locals y = st.locals y) ∧
    (∀ y, y ≠ "peq" → s.arrs y = st.arrs y)
  obtain ⟨S1, ⟨hZ, hL1, hA1⟩, hx1⟩ := exec_for0 (Inv := ZI) (n := nb * 2048) (st := st) (i := "t")
    (hi := DSL.v "nb" * 2048) (body := DSL.st "peq" (DSL.v "t") 0) (by omega)
    (ev_mul (x_var hSnb) (ev_lit _ 2048))
    (fun t s ht hI => by
      obtain ⟨hz, hl, ha'⟩ := hI
      obtain ⟨s', hx, hz', hl', ha''⟩ := zero_step sz t (by omega) (by omega) s hz
      refine ⟨s', hx, hz', fun y hy => ?_, fun y hy => by rw [ha'' y hy, ha' y hy]⟩
      rw [hl' y]; simp [hy, hl y hy])
    ⟨⟨P0, hP0, hP0e, hP0s, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  -- lane loop
  let S1' := S1.setLocal "t" (N64 (nb * 2048))
  let OI := fun l (s : State) => XFInv a m nb sz l 0 s ∧
    (∀ y, y ∉ ["t", "l", "lm", "i", "idx"] → s.locals y = st.locals y) ∧ (∀ y, y ≠ "peq" → s.arrs y = st.arrs y)
  have hO0 : OI 0 S1' := by
    obtain ⟨P, hP, hPe, hPs, hPd⟩ := hZ
    refine ⟨⟨P, by simpa [S1'] using hP, hPe, hPs, fun c hc k hk l hl => ⟨0, hPd _ (by have := idx_lt hc hk; omega),
      fun t _ => by simp [fbound]⟩⟩, fun y hy => ?_, fun y hy => by simpa [S1'] using hA1 y hy⟩
    have : y ≠ "t" := by intro h; subst h; simp at hy
    simp [S1', this, hL1 y this]
  obtain ⟨S2, ⟨hF8, hL2, hA2⟩, hx2⟩ := exec_for0 (Inv := OI) (n := 8) (st := S1') (i := "l")
    (hi := (8 : Expr)) (body := DSL.block ["lm" ::= DSL.v "l" * DSL.v "m", DSL.for_ "i" 0 (DSL.v "m") fillX])
    (by decide) rfl
    (fun l s hl hI => by
      obtain ⟨hf, hls, has⟩ := hI
      let s0 := s.setLocal "l" (N64 l)
      let s1 := s0.setLocal "lm" (N64 (l * m))
      have hms : s.locals "m" = some (N64 m) := by rw [hls "m" (by simp)]; exact hSm
      have E1 : exec ("lm" ::= DSL.v "l" * DSL.v "m") s0 = some s1 :=
        exec_assign_of (ev_mul (x_var (by simp [s0])) (x_var (by simp [s0, hms])))
      let II := fun i (q : State) => XFInv a m nb sz l i q ∧
        (∀ y, y ≠ "i" → y ≠ "idx" → q.locals y = s1.locals y) ∧ (∀ y, y ≠ "peq" → q.arrs y = s.arrs y)
      have hf' : XFInv a m nb sz l 0 s1 := by
        obtain ⟨P, hP, rest⟩ := hf; exact ⟨P, by simp [s1, s0, hP], rest⟩
      obtain ⟨S, ⟨hfS, hlS, haS⟩, hxS⟩ := exec_for0 (Inv := II) (n := m) (st := s1) (i := "i")
        (hi := DSL.v "m") (body := fillX) (by omega) (x_var (by simp [s1, s0, hms]))
        (fun i q hi hq => by
          obtain ⟨hfq, hlq, haq⟩ := hq
          obtain ⟨q', hx, hf'', hl', ha'⟩ := fillX_step ha hm hnb hsz l i hl hi q
            (by rw [hlq "nb" (by simp) (by simp)]; simp [s1, s0]; rw [hls "nb" (by simp)]; exact hSnb)
            (by rw [hlq "l" (by simp) (by simp)]; simp [s1, s0])
            (by rw [hlq "lm" (by simp) (by simp)]; simp [s1])
            (by rw [haq "a" (by simp), has "a" (by simp)]; exact hSa) hfq
          exact ⟨q', hx, hf'', fun y h1 h2 => by rw [hl' y h1 h2, hlq y h1 h2],
            fun y hy => by rw [ha' y hy, haq y hy]⟩)
        ⟨hf', fun _ _ _ => rfl, fun y _ => by simp [s1, s0]⟩
      refine ⟨S.setLocal "i" (N64 m), ?_, ?_, ?_, ?_⟩
      · simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
        rw [exec_seq_of E1]; exact hxS
      · obtain ⟨P, hP, hPe, hPs, hPd⟩ := hfS
        refine ⟨P, by simpa using hP, hPe, hPs, fun c hc k hk l' hl' => ?_⟩
        obtain ⟨x, hx, hb⟩ := hPd c hc k hk l' hl'
        exact ⟨x, hx, fun t ht => by rw [hb t ht, fbound_next]⟩
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        obtain ⟨h1, h2, h3, h4, h5⟩ := hy
        simp only [State.setLocal_locals, h4, ite_false]
        rw [hlS y h4 h5]; simp [s1, s0, h2, h3]; exact hls y (by simp [h1, h2, h3, h4, h5])
      · intro y hy; simp only [State.setLocal_arrs]; rw [haS y hy, has y hy])
    hO0
  refine ⟨S2.setLocal "l" (N64 8), ?_, ?_, ?_, ?_⟩
  · have e : x8PeqStmt = .seq (.loop "t" (.lit (.u64 (BitVec.ofNat 64 0))) (DSL.v "nb" * 2048)
        (DSL.st "peq" (DSL.v "t") 0)) (.loop "l" (.lit (.u64 (BitVec.ofNat 64 0))) (8 : Expr)
        (DSL.block ["lm" ::= DSL.v "l" * DSL.v "m", DSL.for_ "i" 0 (DSL.v "m") fillX])) := rfl
    rw [e, exec_seq_of hx1]; exact hx2
  · obtain ⟨P, hP, hPe, hPs, hPd⟩ := hF8
    refine ⟨P, by simpa using hP, hPs, hPe, by omega, fun c hc k hk l hl => ?_⟩
    obtain ⟨x, hx, hb⟩ := hPd c hc k hk l hl
    refine ⟨x, hx, fun t ht hmt => ?_⟩
    rw [hb t ht]
    have hlen := lane_length ha hl
    have h1 : fbound m 8 0 l = m := by simp [fbound, hl]
    have h2 : 64 * k + t < m := by rw [← hlen]; exact hmt
    rw [h1, List.getElem?_eq_getElem hmt]
    simp [h2]
  · intro y hy
    have : y ≠ "l" := by intro h; subst h; simp at hy
    simp [this, hL2 y hy]
  · intro y hy; simp [hA2 y hy]

end LeanHPC.Kernels.Myers
