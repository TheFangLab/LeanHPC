/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the banded Myers kernel: one column

The state after column `j` of a round encodes column `j` of the banded matrix
`BE` (`Algo.Myers.Band`) of that round's geometry `g` in the blocks
`fbF j … nb-1`, and `score = BE j (botF j)`.  `band_column_step` shows that
`bandColumnStmt` maintains this from `j` to `j+1`.
-/
import LeanHPC.Kernels.Myers.BandKernel
import LeanHPC.Kernels.Myers.BandParams
import LeanHPC.Kernels.Myers.Proof
import LeanHPC.IR.NatEval

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

/-- The context of a round: geometry `g` belongs to `a`, `b`. -/
structure Ctx (a b : List (BitVec 8)) (g : Geo) : Prop where
  m_eq : g.m = a.length
  n_eq : g.n = b.length
  ok : g.OK

section
variable (a b : List (BitVec 8)) (g : Geo)

/-- The banded matrix of a round, row index first. -/
def FB (i j : Nat) : Int := BE a b g.topF g.botF j i

/-- Block `q` of column `j` of the banded matrix is encoded by `x` (`Pv`) and `y` (`Mv`). -/
def BEnc (j q : Nat) (x y : BitVec 64) : Prop :=
  ∀ t < 64, 64 * q + t < a.length →
    x.getLsbD t = decide (FB a b g (64 * q + t + 1) j - FB a b g (64 * q + t) j = 1) ∧
    y.getLsbD t = decide (FB a b g (64 * q + t + 1) j - FB a b g (64 * q + t) j = -1)

/-- `pv`/`mv`: blocks `lo ≤ q < k` encode column `j+1`, blocks `k ≤ q < nb` column `j`. -/
def VecB (j lo k : Nat) (PV MV : Buf) : Prop :=
  PV.elt = .u64 ∧ MV.elt = .u64 ∧ g.nb ≤ PV.size ∧ g.nb ≤ MV.size ∧
  ∀ q, lo ≤ q → q < g.nb → ∃ x y, PV.data q = some (.u64 x) ∧ MV.data q = some (.u64 y) ∧
    BEnc a b g (if q < k then j + 1 else j) q x y

end

section
variable {a b : List (BitVec 8)} {g : Geo}

theorem Ctx.deltas (_C : Ctx a b g) (j : Nat) :
    (∀ i, -1 ≤ FB a b g (i + 1) j - FB a b g i j ∧ FB a b g (i + 1) j - FB a b g i j ≤ 1) ∧
    (∀ i, -1 ≤ FB a b g i (j + 1) - FB a b g i j ∧ FB a b g i (j + 1) - FB a b g i j ≤ 1) :=
  BE_deltas a b g.topF g.botF (fun j => Geo.topF_le_botF j) (fun j => Geo.botF_mono j) j

theorem Ctx.nonneg (_C : Ctx a b g) (i j : Nat) (hi : i ≤ a.length) (hj : j ≤ b.length) :
    0 ≤ FB a b g i j := by
  have := D_le_BE a b g.topF g.botF j hj i hi
  simp only [FB]; simp only [D] at this; omega

theorem Ctx.le_add (_C : Ctx a b g) (i j : Nat) : FB a b g i j ≤ i + j :=
  BE_le_add a b g.topF g.botF j i

/-- Below the computed region, rows add `+1` each. -/
theorem Ctx.below (_C : Ctx a b g) (j r d : Nat) (hr : g.botF j ≤ r) :
    FB a b g (r + d) j = FB a b g r j + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := BE_dv_below a b g.topF g.botF (fun j => Geo.topF_le_botF j) j (r + d) (by omega)
    simp only [FB] at ih ⊢
    rw [show r + (d + 1) = r + d + 1 by omega, this, ih]; push_cast; omega

/-- A block entirely below the computed region of column `j+1` encodes the same
deltas in columns `j` and `j+1`. -/
theorem Ctx.enc_below (C : Ctx a b g) (j q : Nat) (hq : g.lbF (j + 1) < q) (x y : BitVec 64)
    (h : BEnc a b g j q x y) : BEnc a b g (j + 1) q x y := by
  intro t ht hm
  have hb1 : g.botF (j + 1) ≤ 64 * q + t := by unfold Geo.botF; omega
  have hb0 : g.botF j ≤ 64 * q + t := Nat.le_trans (Geo.botF_mono j) hb1
  have e1 := C.below (j + 1) (64 * q + t) 1 hb1
  have e0 := C.below j (64 * q + t) 1 hb0
  have := h t ht hm
  rw [e0, show ∀ z : Int, z + ((1 : Nat) : Int) - z = 1 from fun z => by omega] at this
  rw [e1, show ∀ z : Int, z + ((1 : Nat) : Int) - z = 1 from fun z => by omega]
  exact this

/-- `blockStep_correct_gen` specialised to the banded matrix and the encodings. -/
theorem Ctx.block_enc (C : Ctx a b g) (j q : Nat) (hj : j < b.length)
    (hq1 : g.fbF (j + 1) ≤ q) (hq2 : q ≤ g.lbF (j + 1)) (x y eqv : BitVec 64) (hxy : BEnc a b g j q x y)
    (heq : ∀ t (_ : t < 64) (hm : 64 * q + t < a.length), eqv.getLsbD t = decide ((a[64 * q + t]'hm).toNat = b[j].toNat)) :
    let o := blockStep x y eqv (decide (FB a b g (64 * q) (j + 1) - FB a b g (64 * q) j = 1))
      (decide (FB a b g (64 * q) (j + 1) - FB a b g (64 * q) j = -1))
    BEnc a b g (j + 1) q o.pv o.mv ∧
    ∀ t < 64, 64 * q + t < a.length →
      o.ph.getLsbD t = decide (FB a b g (64 * q + t + 1) (j + 1) - FB a b g (64 * q + t + 1) j = 1) ∧
      o.mh.getLsbD t = decide (FB a b g (64 * q + t + 1) (j + 1) - FB a b g (64 * q + t + 1) j = -1) := by
  intro o
  have hjn : j + 1 ≤ g.n := by rw [C.n_eq]; omega
  have htop := g.topF_eq C.ok (j + 1) hjn
  have hrows := g.lb_rows C.ok (j + 1)
  have hm := C.m_eq
  let v := min 64 (a.length - 64 * q)
  have H := blockStep_correct_gen (by decide : 0 < 64) (FB a b g) (fun i => decide (a[i]? = b[j]?))
    x y eqv _ _ j (64 * q) v (by omega)
    (fun k hk => by
      have := BE_comp a b g.topF g.botF j (64 * q + k) (by omega) (by unfold Geo.botF; omega)
      rw [mc_ite] at this
      simpa [FB] using this)
    (fun k _ => (C.deltas j).1 (64 * q + k)) ((C.deltas j).2 (64 * q))
    (fun t ht => (hxy t (by omega) (by omega)).1) (fun t ht => (hxy t (by omega) (by omega)).2)
    (fun t ht => by
      rw [heq t (by omega) (by omega)]
      simp [List.getElem?_eq_getElem (show 64 * q + t < a.length by omega), List.getElem?_eq_getElem hj,
        BitVec.toNat_inj]) rfl rfl
  refine ⟨fun t ht hm' => ?_, fun t ht hm' => ?_⟩
  · have := H t (by omega); exact ⟨this.2.2.1, this.2.2.2⟩
  · have := H t (by omega); exact ⟨this.1, this.2.1⟩

end

/-- Locals written by the block loop. -/
def blkL : List String := ["k", "hp", "hn", "pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"]

/-- Invariant of the block loop of column `j` before block `q`, relative to the
state `Sc` at the start of the loop. -/
def BlkB (a b : List (BitVec 8)) (g : Geo) (Sc : State) (j q : Nat) (st : State) : Prop :=
  (∀ y, y ∉ blkL → st.locals y = Sc.locals y) ∧ (∀ y, y ≠ "pv" → y ≠ "mv" → st.arrs y = Sc.arrs y) ∧
  st.locals "hp" = some (.u64 (bit0 64 (decide (FB a b g (64 * q) (j + 1) - FB a b g (64 * q) j = 1)))) ∧
  st.locals "hn" = some (.u64 (bit0 64 (decide (FB a b g (64 * q) (j + 1) - FB a b g (64 * q) j = -1)))) ∧
  ∃ PV MV, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ VecB a b g j (g.fbF (j + 1)) q PV MV

/-- What the block loop needs from its start state. -/
structure ScOK (a b : List (BitVec 8)) (g : Geo) (PEQ : Buf) (j : Nat) (Sc : State) : Prop where
  base : Sc.locals "base" = some (.u64 (BitVec.ofNat 64 (((b[j]?.map BitVec.toNat).getD 0) * g.nb)))
  peq : Sc.arrs "peq" = some PEQ
  peqOK : PeqOK a g.nb PEQ

/-- One iteration of the block loop for a full block `fbF (j+1) ≤ q < lbF (j+1)`. -/
theorem band_fullBlock_step {a b : List (BitVec 8)} {g : Geo} (C : Ctx a b g) (PEQ : Buf) (Sc : State)
    (j : Nat) (hj : j < b.length) (hSc : ScOK a b g PEQ j Sc) (q : Nat) (hq1 : g.fbF (j + 1) ≤ q)
    (hq2 : q < g.lbF (j + 1)) (st : State) (hI : BlkB a b g Sc j q st) :
    ∃ st', exec fullBlockStmt (st.setLocal "k" (.u64 (BitVec.ofNat 64 q))) = some st' ∧
      BlkB a b g Sc j (q + 1) st' := by
  obtain ⟨hL, hA, hhp, hhn, PV, MV, hpv, hmv, hPVe, hMVe, hPVs, hMVs, hblk⟩ := hI
  have hrows := g.lb_rows C.ok (j + 1)
  have hlb := g.lbF_lt C.ok (j + 1)
  have hm := C.m_eq
  have hbd := C.ok.bound
  have hnb : 256 * g.nb < 2 ^ 63 := by unfold Geo.nb; omega
  obtain ⟨x, y, hx, hy, henc⟩ := hblk q hq1 (by omega)
  simp only [Nat.lt_irrefl, ite_false] at henc
  obtain ⟨hPe, hPs, hPd⟩ := hSc.peqOK
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc q (by omega)
  have hbase : st.locals "base" = some (.u64 (BitVec.ofNat 64 (b[j].toNat * g.nb))) := by
    rw [hL "base" (by simp [blkL]), hSc.base, base_val b j hj]
  have hidx := idx_lt hc (show q < g.nb by omega)
  have eidx : (BitVec.ofNat 64 (b[j].toNat * g.nb) + BitVec.ofNat 64 q).toNat = b[j].toNat * g.nb + q :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := C.block_enc j q hj hq1 (by omega) x y eqv henc heqb
  obtain ⟨st1, hx1, hpv1, hmv1, hph1, hmh1, hloc1, harr1⟩ :=
    blockStmt_exec (st.setLocal "k" (.u64 (BitVec.ofNat 64 q))) "k" q (by omega) (by simp) PV MV PEQ x y eqv
      (BitVec.ofNat 64 (b[j].toNat * g.nb)) (decide (FB a b g (64 * q) (j + 1) - FB a b g (64 * q) j = 1))
      (decide (FB a b g (64 * q) (j + 1) - FB a b g (64 * q) j = -1)) (by simp) (by simp [hpv]) (by simp [hmv])
      (by simp [hA "peq" (by simp) (by simp), hSc.peq])
      (by simp [hbase]) (by simp [hhp]) (by simp [hhn]) (by omega) (by omega) hPVe hMVe hx hy
      (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  generalize blockStep x y eqv _ _ = o at hbo hho hpv1 hmv1 hph1 hmh1
  have e63 : (BitVec.ofNat 64 63).toNat = 63 := rfl
  have hph63 := (hho 63 (by omega) (by omega)).1
  have hmh63 := (hho 63 (by omega) (by omega)).2
  rw [show 64 * q + 63 + 1 = 64 * (q + 1) by omega] at hph63 hmh63
  let hpv' := bit0 64 (decide (FB a b g (64 * (q + 1)) (j + 1) - FB a b g (64 * (q + 1)) j = 1))
  let hnv' := bit0 64 (decide (FB a b g (64 * (q + 1)) (j + 1) - FB a b g (64 * (q + 1)) j = -1))
  have E2 : exec ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63)))) st1 =
      some (st1.setLocal "hp" (.u64 hpv')) := by
    apply exec_assign_of
    simp only [eval_bin, eval_var, eval_lit, hph1, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, ite_false, e63, Nat.reduceLT, ite_true, Option.map_some]
    rw [shr63_eq, hph63]
  have E3 : exec ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63))))
      (st1.setLocal "hp" (.u64 hpv')) = some ((st1.setLocal "hp" (.u64 hpv')).setLocal "hn" (.u64 hnv')) := by
    apply exec_assign_of
    simp only [eval_bin, eval_var, eval_lit, State.setLocal_locals, String.reduceEq, ite_false, hmh1,
      Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, e63, Nat.reduceLT, ite_true,
      Option.map_some]
    rw [shr63_eq, hmh63]
  refine ⟨(st1.setLocal "hp" (.u64 hpv')).setLocal "hn" (.u64 hnv'), ?_, ?_⟩
  · show exec (.seq (blockStmt (.var "k")) (.seq ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63))))
      ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63)))))) _ = _
    rw [exec_seq_of hx1, exec_seq_of E2, E3]
  · refine ⟨fun z hz => ?_, fun z h1 h2 => ?_, by simp [hpv'], by simp [hnv'],
      PV.write q (.u64 o.pv), MV.write q (.u64 o.mv), by simpa using hpv1, by simpa using hmv1,
      by simpa using hPVe, by simpa using hMVe, by simpa using hPVs, by simpa using hMVs, ?_⟩
    · simp only [blkL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      have := hloc1 z (by simp [hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2])
      simp only [State.setLocal_locals, hz.2.1, hz.2.2.1, ite_false]
      rw [this]; simp only [State.setLocal_locals, hz.1, ite_false]
      exact hL z (by simp [blkL, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2])
    · simp only [State.setLocal_arrs]; rw [harr1 z h1 h2]; simp only [State.setLocal_arrs]; exact hA z h1 h2
    · intro qq hqq1 hqq2
      by_cases hqq : qq = q
      · subst hqq
        exact ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo⟩
      · obtain ⟨x', y', hx', hy', henc'⟩ := hblk qq hqq1 hqq2
        refine ⟨x', y', by simp [hqq, hx'], by simp [hqq, hy'], ?_⟩
        have : (qq < q + 1) ↔ (qq < q) := by omega
        simpa [this] using henc'

/-! ## Evaluating the band arithmetic -/

section
open DSL

theorem ev_var {st : State} {x : String} {v : Val} (h : st.locals x = some v) : eval st (.var x) = some v := h

theorem ev_sel_any {st : State} {c e₁ e₂ : Expr} {cv : Bool} {v₁ v₂ : Val} (hc : eval st c = some (.bool cv))
    (h₁ : eval st e₁ = some v₁) (h₂ : eval st e₂ = some v₂) :
    eval st (.select c e₁ e₂) = some (if cv then v₁ else v₂) := by
  rw [eval_select_eq, hc]; cases cv <;> simp [h₁, h₂]

theorem ev_sub_any {st : State} {e₁ e₂ : Expr} {x y : BitVec 64} (h₁ : eval st e₁ = some (.u64 x))
    (h₂ : eval st e₂ = some (.u64 y)) : eval st (.bin .sub e₁ e₂) = some (.u64 (x - y)) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, arithBV]

theorem ev_min {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (.u64 (BitVec.ofNat 64 x)))
    (h₂ : eval st e₂ = some (.u64 (BitVec.ofNat 64 y))) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    eval st (DP.minE e₁ e₂) = some (.u64 (BitVec.ofNat 64 (min x y))) := by
  simp only [DP.minE, DSL.sel_def, DSL.lt_def']
  rw [ev_sel (ev_lt h₁ h₂ hx hy) h₁ h₂]
  congr 3; simp only [decide_eq_true_eq]; split <;> omega

theorem ev_max {st : State} {e₁ e₂ : Expr} {x y : Nat} (h₁ : eval st e₁ = some (.u64 (BitVec.ofNat 64 x)))
    (h₂ : eval st e₂ = some (.u64 (BitVec.ofNat 64 y))) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    eval st (maxE e₁ e₂) = some (.u64 (BitVec.ofNat 64 (max x y))) := by
  simp only [maxE, DSL.sel_def, DSL.lt_def']
  rw [ev_sel (ev_lt h₁ h₂ hx hy) h₂ h₁]
  congr 3; simp only [decide_eq_true_eq]; split <;> omega

/-- `fb = (max 1 (jj ⊖ qlo) - 1) >> 6`. -/
theorem ev_fb {st : State} {J Q : Nat} (hJ : st.locals "jj" = some (.u64 (BitVec.ofNat 64 J)))
    (hQ : st.locals "qlo" = some (.u64 (BitVec.ofNat 64 Q))) (hJb : J < 2 ^ 63) (hQb : Q < 2 ^ 63) :
    eval st ((maxE 1 (sel (v "qlo" <ᵤ v "jj") (v "jj" - v "qlo") 0) - 1) >>> 6) =
      some (.u64 (BitVec.ofNat 64 ((max 1 (J - Q) - 1) / 64))) := by
  have inner : eval st (sel (v "qlo" <ᵤ v "jj") (v "jj" - v "qlo") 0) = some (.u64 (BitVec.ofNat 64 (J - Q))) := by
    simp only [DSL.sel_def, DSL.lt_def', DSL.sub_def, DSL.v_def, DSL.ofNat_def]
    by_cases h : Q < J
    · rw [ev_sel (ev_lt (ev_var hQ) (ev_var hJ) (by omega) (by omega))
        (ev_sub (ev_var hJ) (ev_var hQ) (by omega) (by omega)) (ev_lit st 0)]
      simp [h]
    · rw [ev_sel_any (ev_lt (ev_var hQ) (ev_var hJ) (by omega) (by omega))
        (ev_sub_any (ev_var hJ) (ev_var hQ)) (ev_lit st 0)]
      simp [h, show J - Q = 0 by omega]
  have hm := ev_max (ev_lit st 1) inner (by omega) (by omega)
  have h := ev_shr (ev_sub hm (ev_lit st 1) (by omega) (by omega)) (show 6 < 64 by omega) (by omega)
  rw [show (2 : Nat) ^ 6 = 64 by rfl] at h
  exact h

/-- `last = (min m (jj + qhi) - 1) >> 6`. -/
theorem ev_last {st : State} {M J Q : Nat} (hM : st.locals "m" = some (.u64 (BitVec.ofNat 64 M)))
    (hJ : st.locals "jj" = some (.u64 (BitVec.ofNat 64 J)))
    (hQ : st.locals "qhi" = some (.u64 (BitVec.ofNat 64 Q))) (hMb : M < 2 ^ 62) (hJb : J < 2 ^ 62)
    (hQb : Q < 2 ^ 62) (hM1 : 1 ≤ M) (hJ1 : 1 ≤ J) :
    eval st ((DP.minE (v "m") (v "jj" + v "qhi") - 1) >>> 6) =
      some (.u64 (BitVec.ofNat 64 ((max 1 (min M (J + Q)) - 1) / 64))) := by
  have hs := ev_add (ev_var hJ) (ev_var hQ)
  have hmin := ev_min (ev_var hM) hs (by omega) (by omega)
  have h := ev_shr (ev_sub hmin (ev_lit st 1) (by omega) (by omega)) (show 6 < 64 by omega) (by omega)
  rw [show (2 : Nat) ^ 6 = 64 by rfl] at h
  rw [show max 1 (min M (J + Q)) = min M (J + Q) by omega]
  exact h

/-- `botn = min ((last + 1) << 6) m`. -/
theorem ev_botn {st : State} {L M : Nat} (hL : st.locals "last" = some (.u64 (BitVec.ofNat 64 L)))
    (hM : st.locals "m" = some (.u64 (BitVec.ofNat 64 M))) (hLb : L < 2 ^ 56) (hMb : M < 2 ^ 62) :
    eval st (DP.minE ((v "last" + 1) <<< (6 : Expr)) (v "m")) =
      some (.u64 (BitVec.ofNat 64 (min (64 * (L + 1)) M))) := by
  have h1 := ev_shl (ev_add (ev_var hL) (ev_lit st 1)) (show 6 < 64 by omega)
  rw [show (L + 1) * 2 ^ 6 = 64 * (L + 1) by omega] at h1
  exact ev_min h1 (ev_var hM) (by omega) (by omega)

end

/-! ## One column -/

/-- Locals written by a column. -/
def colL : List String := ["j", "jj", "fb", "last", "botn", "score", "bot", "base", "hp", "hn", "k", "lb",
  "pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"]

/-- What a round provides to its columns (`S0`: the state before the column loop). -/
structure RoundOK (a b : List (BitVec 8)) (g : Geo) (PEQ : Buf) (S0 : State) : Prop where
  m : S0.locals "m" = some (.u64 (BitVec.ofNat 64 a.length))
  nb : S0.locals "nb" = some (.u64 (BitVec.ofNat 64 g.nb))
  qlo : S0.locals "qlo" = some (.u64 (BitVec.ofNat 64 g.qlo))
  qhi : S0.locals "qhi" = some (.u64 (BitVec.ofNat 64 g.qhi))
  arrA : S0.arrs "a" = some (DP.bytes a)
  arrB : S0.arrs "b" = some (DP.bytes b)
  peq : S0.arrs "peq" = some PEQ
  peqOK : PeqOK a g.nb PEQ

/-- Invariant of the column loop: the state encodes column `j` of the banded matrix. -/
def ColB (a b : List (BitVec 8)) (g : Geo) (S0 : State) (j : Nat) (st : State) : Prop :=
  (∀ y, y ∉ colL → st.locals y = S0.locals y) ∧ (∀ y, y ≠ "pv" → y ≠ "mv" → st.arrs y = S0.arrs y) ∧
  st.locals "bot" = some (.u64 (BitVec.ofNat 64 (g.botF j))) ∧
  st.locals "score" = some (.u64 (BitVec.ofNat 64 (FB a b g (g.botF j) j).toNat)) ∧
  ∃ PV MV, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ VecB a b g j (g.fbF j) 0 PV MV

theorem Geo.q_bounds {g : Geo} (h : g.OK) : g.qlo < 2 ^ 62 ∧ g.qhi < 2 ^ 62 := by
  have := h.kt_lt; have := h.bound
  unfold Geo.qlo Geo.qhi Geo.p Geo.xlo Geo.xhi; constructor <;> split <;> omega

theorem Geo.nb_lt {g : Geo} (h : g.OK) : 256 * g.nb < 2 ^ 63 := by
  have := h.bound; unfold Geo.nb; omega

/-- Score update in the banded matrix. -/
theorem score_upd (S d : Int) (hS : 0 ≤ S) (hd : -1 ≤ d ∧ d ≤ 1) (hSd : 0 ≤ S + d) (hb : S + 1 < 2 ^ 64) :
    BitVec.ofNat 64 S.toNat + bit0 64 (decide (d = 1)) - bit0 64 (decide (d = -1)) =
      BitVec.ofNat 64 (S + d).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : S.toNat < 2 ^ 64 := by omega
  have h2 : (S + d).toNat < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_bit0, toNat_bit0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases this with h | h | h <;> subst h <;> simp <;> omega

-- The linter misreports arguments of a `simp only` whose removal breaks the proof.
set_option linter.unusedSimpArgs false in
theorem band_column_step {a b : List (BitVec 8)} {g : Geo} (C : Ctx a b g) (PEQ : Buf) (S0 : State)
    (hR : RoundOK a b g PEQ S0) (j : Nat) (hj : j < b.length) (st : State) (hI : ColB a b g S0 j st) :
    ∃ st', exec bandColumnStmt (st.setLocal "j" (.u64 (BitVec.ofNat 64 j))) = some st' ∧
      ColB a b g S0 (j + 1) st' := by
  obtain ⟨hL, hA, hbot, hscore, PV, MV, hpv, hmv, hV⟩ := hI
  have hm := C.m_eq
  have hn := C.n_eq
  have hbd := C.ok.bound
  have hpos := C.ok.pos
  have hq := Geo.q_bounds C.ok
  have hnb := Geo.nb_lt C.ok
  have hjn : j + 1 ≤ g.n := by omega
  have hfl := g.fbF_le_lbF C.ok (j + 1) hjn
  have hlb := g.lbF_lt C.ok (j + 1)
  have hrows := g.lb_rows C.ok (j + 1)
  have hbge := g.botF_ge C.ok (j + 1)
  have hbmono := g.botF_mono j
  have hfmono := g.fbF_mono j
  have htop := g.topF_eq C.ok (j + 1) hjn
  have hbm : g.botF (j + 1) ≤ a.length := by unfold Geo.botF; omega
  have hbm0 : g.botF j ≤ a.length := by unfold Geo.botF; omega
  -- values from the round
  have lm : st.locals "m" = some (.u64 (BitVec.ofNat 64 a.length)) := by rw [hL "m" (by simp [colL])]; exact hR.m
  have lnb : st.locals "nb" = some (.u64 (BitVec.ofNat 64 g.nb)) := by rw [hL "nb" (by simp [colL])]; exact hR.nb
  have lqlo : st.locals "qlo" = some (.u64 (BitVec.ofNat 64 g.qlo)) := by
    rw [hL "qlo" (by simp [colL])]; exact hR.qlo
  have lqhi : st.locals "qhi" = some (.u64 (BitVec.ofNat 64 g.qhi)) := by
    rw [hL "qhi" (by simp [colL])]; exact hR.qhi
  have ab : st.arrs "b" = some (DP.bytes b) := by rw [hA "b" (by simp) (by simp)]; exact hR.arrB
  have apeq : st.arrs "peq" = some PEQ := by rw [hA "peq" (by simp) (by simp)]; exact hR.peq
  -- names
  let fb' := g.fbF (j + 1)
  let lb' := g.lbF (j + 1)
  let bot' := g.botF (j + 1)
  have hS0nn := C.nonneg (g.botF j) j hbm0 (by omega)
  have hS1nn := C.nonneg bot' j hbm (by omega)
  have hS1 : FB a b g bot' j = FB a b g (g.botF j) j + ((bot' - g.botF j : Nat) : Int) := by
    have := C.below j (g.botF j) (bot' - g.botF j) (Nat.le_refl _)
    rw [show g.botF j + (bot' - g.botF j) = bot' by omega] at this; exact this
  have hSle := C.le_add bot' j
  have htopd : FB a b g (64 * fb') (j + 1) - FB a b g (64 * fb') j = 1 := by
    have := BE_dh_above a b g.topF g.botF j (64 * fb') (by omega)
    simp only [FB]; omega
  -- the straight-line prefix
  let st0 := st.setLocal "j" (.u64 (BitVec.ofNat 64 j))
  let st1 := st0.setLocal "jj" (.u64 (BitVec.ofNat 64 (j + 1)))
  let st2 := st1.setLocal "fb" (.u64 (BitVec.ofNat 64 fb'))
  let st3 := st2.setLocal "last" (.u64 (BitVec.ofNat 64 lb'))
  let st4 := st3.setLocal "botn" (.u64 (BitVec.ofNat 64 bot'))
  let st5 := st4.setLocal "score" (.u64 (BitVec.ofNat 64 (FB a b g bot' j).toNat))
  let st6 := st5.setLocal "bot" (.u64 (BitVec.ofNat 64 bot'))
  let st7 := st6.setLocal "base" (.u64 (BitVec.ofNat 64 (b[j].toNat * g.nb)))
  let st8 := st7.setLocal "hp" (.u64 (bit0 64 (decide (FB a b g (64 * fb') (j + 1) - FB a b g (64 * fb') j = 1))))
  let st9 := st8.setLocal "hn" (.u64 (bit0 64 (decide (FB a b g (64 * fb') (j + 1) - FB a b g (64 * fb') j = -1))))
  have E1 : exec ("jj" ::= DSL.v "j" + 1) st0 = some st1 :=
    exec_assign_of (ev_add (ev_var (by simp [st0])) (ev_lit _ 1))
  have E2 : exec ("fb" ::= (maxE 1 (DSL.sel (DSL.v "qlo" <ᵤ DSL.v "jj") (DSL.v "jj" - DSL.v "qlo") 0) - 1) >>> 6) st1 =
      some st2 :=
    exec_assign_of (ev_fb (J := j + 1) (Q := g.qlo) (by simp [st1]) (by simp [st1, st0, lqlo]) (by omega) (by omega))
  have E3 : exec ("last" ::= (DP.minE (DSL.v "m") (DSL.v "jj" + DSL.v "qhi") - 1) >>> 6) st2 = some st3 := by
    apply exec_assign_of
    have := ev_last (st := st2) (M := a.length) (J := j + 1) (Q := g.qhi) (by simp [st2, st1, st0, lm])
      (by simp [st2, st1]) (by simp [st2, st1, st0, lqhi]) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [this]; simp [lb', Geo.lbF, hm]
  have E4 : exec ("botn" ::= DP.minE ((DSL.v "last" + 1) <<< (6 : Expr)) (DSL.v "m")) st3 = some st4 := by
    apply exec_assign_of
    rw [ev_botn (L := lb') (M := a.length) (by simp [st3]) (by simp [st3, st2, st1, st0, lm]) (by omega) (by omega)]
    simp only [bot', lb', Geo.botF, hm]
  have E5 : exec ("score" ::= DSL.v "score" + (DSL.v "botn" - DSL.v "bot")) st4 = some st5 := by
    apply exec_assign_of
    have h := ev_add (st := st4) (e₁ := .var "score") (e₂ := .bin .sub (.var "botn") (.var "bot"))
      (x := (FB a b g (g.botF j) j).toNat) (y := bot' - g.botF j)
      (ev_var (by simp [st4, st3, st2, st1, st0, hscore]))
      (ev_sub (x := bot') (y := g.botF j) (ev_var (by simp [st4])) (ev_var (by simp [st4, st3, st2, st1, st0, hbot]))
        (by omega) (by omega))
    refine Eq.trans h ?_
    congr 3; omega
  have E6 : exec ("bot" ::= DSL.v "botn") st5 = some st6 := exec_assign_of (by simp [st5, st4])
  have ej : j % 18446744073709551616 = j := Nat.mod_eq_of_lt (by omega)
  have E7 : exec ("base" ::= DSL.cast .u64 (DSL.ld "b" (DSL.v "j")) * DSL.v "nb") st6 = some st7 := by
    apply exec_assign_of
    simp [st6, st5, st4, st3, st2, st1, st0, eval_load_eq, ab, lnb, DP.bytes, Buf.ofList, ej, hj, evalCast,
      Val.ofNat, Val.toNat, evalBin, binBV, BinOp.isCmp, arithBV]
    rw [← ofNat_mul64]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have E8 : exec ("hp" ::= 1) st7 = some st8 := by
    apply exec_assign_of; simp [htopd]; rfl
  have E9 : exec ("hn" ::= 0) st8 = some st9 := by
    apply exec_assign_of; simp [htopd]; rfl
  -- the block loop over `fb ≤ k < last`
  have hlk9 : ∀ y, y ∉ colL → st9.locals y = st.locals y := by
    intro y hy
    simp only [colL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1,
      hy.2.2.2.2.2.1, hy.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.1]
  have hSc : ScOK a b g PEQ j st9 :=
    ⟨by simp [st9, st8, st7, base_val b j hj], by simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, apeq],
      hR.peqOK⟩
  have hB0 : BlkB a b g st9 j (fb' + 0) st9 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, by simp [st9, st8], by simp [st9], PV, MV,
      by simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, hpv],
      by simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, hmv], hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun q hq1 hq2 => ?_⟩
    obtain ⟨x, y, hx, hy, he⟩ := hV.2.2.2.2 q (by omega) hq2
    refine ⟨x, y, hx, hy, ?_⟩
    split
    · exfalso; omega
    · simpa using he
  have hcnt : (BitVec.ofNat 64 lb').toNat - (BitVec.ofNat 64 fb').toNat = lb' - fb' := by
    rw [toNat_ofNat64 (by omega), toNat_ofNat64 (by omega)]
  obtain ⟨S, hBS, hxS⟩ := exec_loop_inv (st := st9) (i := "k") (lo := .var "fb") (hi := .var "last")
    (body := fullBlockStmt) (Inv := fun t s => BlkB a b g st9 j (fb' + t) s)
    (l := BitVec.ofNat 64 fb') (h := BitVec.ofNat 64 lb') (by simp [st9, st8, st7, st6, st5, st4, st3, st2])
    (by simp [st9, st8, st7, st6, st5, st4, st3])
    (fun t s ht hI => by
      rw [hcnt] at ht
      rw [ofNat64_add]
      obtain ⟨s', hx, hI'⟩ := band_fullBlock_step C PEQ st9 j hj hSc (fb' + t) (by omega) (by omega) s hI
      exact ⟨s', hx, by rw [show fb' + (t + 1) = fb' + t + 1 by omega]; exact hI'⟩) hB0
  rw [hcnt, ofNat64_add, show fb' + (lb' - fb') = lb' by omega] at hxS
  replace hBS : BlkB a b g st9 j lb' S := by
    have e : fb' + ((BitVec.ofNat 64 lb').toNat - (BitVec.ofNat 64 fb').toNat) = lb' := by rw [hcnt]; omega
    exact e ▸ hBS
  -- the last block
  obtain ⟨hLS, hAS, hhpS, hhnS, PVS, MVS, hpvS, hmvS, hPVe, hMVe, hPVs, hMVs, hblk⟩ := hBS
  let S' := S.setLocal "k" (.u64 (BitVec.ofNat 64 lb'))
  obtain ⟨x, y, hx, hy, henc⟩ := hblk lb' hfl hlb
  simp only [Nat.lt_irrefl, ite_false] at henc
  obtain ⟨hPe, hPs, hPd⟩ := hR.peqOK
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc lb' hlb
  have hidx := idx_lt hc hlb
  have eidx : (BitVec.ofNat 64 (b[j].toNat * g.nb) + BitVec.ofNat 64 lb').toNat = b[j].toNat * g.nb + lb' :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := C.block_enc j lb' hj hfl (Nat.le_refl _) x y eqv henc heqb
  have lS : ∀ y, y ∉ blkL → S'.locals y = st9.locals y ∨ y = "k" := by
    intro y hy; by_cases h : y = "k"
    · exact Or.inr h
    · left; simp [S', h, hLS y hy]
  obtain ⟨S2, hx2, hpv2, hmv2, hph2, hmh2, hloc2, harr2⟩ :=
    blockStmt_exec S' "last" lb' (by omega) (by simp) PVS MVS PEQ x y eqv
      (BitVec.ofNat 64 (b[j].toNat * g.nb)) (decide (FB a b g (64 * lb') (j + 1) - FB a b g (64 * lb') j = 1))
      (decide (FB a b g (64 * lb') (j + 1) - FB a b g (64 * lb') j = -1))
      (by simp [S', hLS "last" (by simp [blkL]), st9, st8, st7, st6, st5, st4, st3])
      (by simp [S', hpvS]) (by simp [S', hmvS])
      (by simp [S', hAS "peq" (by simp) (by simp), st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, apeq])
      (by simp [S', hLS "base" (by simp [blkL]), st9, st8, st7]) (by simp [S', hhpS]) (by simp [S', hhnS])
      (by omega) (by omega) hPVe hMVe hx hy (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  generalize blockStep x y eqv _ _ = o at hbo hho hpv2 hmv2 hph2 hmh2
  -- the score bit `sb = bot' - 1 - 64 * lb'`
  let sb := bot' - 1 - 64 * lb'
  have hsb : 64 * lb' + sb + 1 = bot' := by omega
  have hsb64 : sb < 64 := by unfold sb bot' Geo.botF; omega
  have hphl := (hho sb hsb64 (by omega)).1
  have hmhl := (hho sb hsb64 (by omega)).2
  rw [hsb] at hphl hmhl
  have lS2 : ∀ y, y ∉ ["pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp", "k"] → y ∉ blkL →
      S2.locals y = st9.locals y := by
    intro y h1 h2
    rw [hloc2 y (fun hh => h1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh ⊢
      rcases hh with h | h | h | h | h | h | h | h | h <;> simp [h]))]
    have : y ≠ "k" := by intro h; simp [h] at h1
    simp [S', this, hLS y h2]
  have E10 : exec ("lb" ::= (DSL.v "bot" - 1) - (DSL.v "last" <<< (6 : Expr))) S2 =
      some (S2.setLocal "lb" (.u64 (BitVec.ofNat 64 sb))) := by
    apply exec_assign_of
    have hb := lS2 "bot" (by simp) (by simp [blkL])
    have hl := lS2 "last" (by simp) (by simp [blkL])
    have h1 := ev_sub (x := bot') (y := 1) (ev_var (by rw [hb]; simp [st9, st8, st7, st6])) (ev_lit S2 1)
      (by omega) (by omega)
    have h2 := ev_shl (s := 6) (x := lb') (ev_var (by rw [hl]; simp [st9, st8, st7, st6, st5, st4, st3])) (by omega)
    rw [show lb' * 2 ^ 6 = 64 * lb' by omega] at h2
    exact Eq.trans (ev_sub h1 h2 (by omega) (by omega)) rfl
  -- the score
  let S3 := S2.setLocal "lb" (.u64 (BitVec.ofNat 64 sb))
  have hdh := (C.deltas j).2 bot'
  have hnn1 := C.nonneg bot' (j + 1) hbm (by omega)
  have esb : (BitVec.ofNat 64 sb).toNat = sb := toNat_ofNat64 (by omega)
  have E11 : exec scoreStmt S3 =
      some (S3.setLocal "score" (.u64 (BitVec.ofNat 64 (FB a b g bot' (j + 1)).toNat))) := by
    apply exec_assign_of
    have hsc := lS2 "score" (by simp) (by simp [blkL])
    simp only [DSL.sub_def, DSL.add_def, DSL.and_def, DSL.shr_def, DSL.v_def, DSL.ofNat_def, eval_bin,
      eval_var, eval_lit, S3, State.setLocal_locals, String.reduceEq, ite_false, ite_true, hsc, hph2, hmh2,
      Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, esb, Option.map_some, hsb64]
    simp only [st9, st8, st7, st6, st5, State.setLocal_locals, String.reduceEq, ite_false, ite_true, Option.bind_some,
      evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, Option.map_some]
    rw [shr_and_one, shr_and_one, hphl, hmhl, score_upd _ _ hS1nn hdh (by omega) (by have := C.le_add bot' j; omega)]
    congr 4; omega
  refine ⟨S3.setLocal "score" (.u64 (BitVec.ofNat 64 (FB a b g bot' (j + 1)).toNat)), ?_, ?_⟩
  · have hxS' : exec (DSL.for_ "k" (DSL.v "fb") (DSL.v "last") fullBlockStmt) st9 =
        some (S.setLocal "k" (.u64 (BitVec.ofNat 64 lb'))) := hxS
    have hx2' : exec (blockStmt (DSL.v "last")) S' = some S2 := hx2
    simp only [bandColumnStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of E4, exec_seq_of E5, exec_seq_of E6,
      exec_seq_of E7, exec_seq_of E8, exec_seq_of E9, exec_seq_of hxS', exec_seq_of hx2', exec_seq_of E10, E11]
  · refine ⟨fun y hy => ?_, fun y h1 h2 => ?_, ?_, by simp; rfl, PVS.write lb' (.u64 o.pv), MVS.write lb' (.u64 o.mv),
      by simpa [S3] using hpv2, by simpa [S3] using hmv2, by simpa using hPVe, by simpa using hMVe,
      by simpa using hPVs, by simpa using hMVs, fun q hq1 hq2 => ?_⟩
    · have hy' := hy
      simp only [colL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hy
      simp only [S3, State.setLocal_locals, n6, n12, ite_false]
      rw [lS2 y (by simp [n11, n13, n14, n15, n16, n17, n18, n19, n20, n21])
        (by simp [blkL, n9, n10, n11, n13, n14, n15, n16, n17, n18, n19, n20, n21]), hlk9 y hy', hL y hy']
    · simp only [S3, State.setLocal_arrs]; rw [harr2 y h1 h2]; simp only [S', State.setLocal_arrs]
      rw [hAS y h1 h2]; simp only [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, State.setLocal_arrs]
      exact hA y h1 h2
    · simp only [S3, State.setLocal_locals, String.reduceEq, ite_false]
      rw [lS2 "bot" (by simp) (by simp [blkL])]; simp [st9, st8, st7, st6]; rfl
    · by_cases hql : q = lb'
      · subst hql; exact ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo⟩
      · by_cases hqlt : q < lb'
        · obtain ⟨x', y', hx', hy', he'⟩ := hblk q hq1 hq2
          exact ⟨x', y', by simp [hql, hx'], by simp [hql, hy'], by simpa [hqlt] using he'⟩
        · obtain ⟨x', y', hx', hy', he'⟩ := hblk q hq1 hq2
          refine ⟨x', y', by simp [hql, hx'], by simp [hql, hy'], ?_⟩
          simp only [hqlt, ite_false] at he'
          simpa using C.enc_below j q (by omega) x' y' he'

end LeanHPC.Kernels.Myers
