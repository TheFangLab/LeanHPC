/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the Myers kernel: one column

`column_step`: executing `columnStmt` for character `b[j]` turns an encoding
of column `j` of the DP matrix (in the `pv`/`mv` buffers) into an encoding of
column `j+1`, and updates `score` from `D(m, j)` to `D(m, j+1)`.
-/
import LeanHPC.Kernels.Myers.Basic
import LeanHPC.Kernels.DP.Proof

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec

section
variable (a b : List (BitVec 8))

/-- Block `k` of column `j` is encoded by the words `x` (`Pv`) and `y` (`Mv`). -/
def BlockEnc (j k : Nat) (x y : BitVec 64) : Prop :=
  ∀ t < 64, 64 * k + t < a.length →
    x.getLsbD t = decide (dv a b j (64 * k + t) = 1) ∧ y.getLsbD t = decide (dv a b j (64 * k + t) = -1)

/-- The match table: word `c*nb + k` has bit `t` set iff `a[64k+t] = c`. -/
def PeqOK (nb : Nat) (P : Buf) : Prop :=
  P.elt = .u64 ∧ 256 * nb ≤ P.size ∧
  ∀ c < 256, ∀ k < nb, ∃ x, P.data (c * nb + k) = some (.u64 x) ∧
    ∀ t (_ : t < 64) (hm : 64 * k + t < a.length), x.getLsbD t = decide ((a[64 * k + t]'hm).toNat = c)

/-- The `pv`/`mv` buffers: blocks below `k` encode column `j+1`, the others column `j`. -/
def VecOK (nb j k : Nat) (PV MV : Buf) : Prop :=
  PV.elt = .u64 ∧ MV.elt = .u64 ∧ nb ≤ PV.size ∧ nb ≤ MV.size ∧
  ∀ kk < nb, ∃ x y, PV.data kk = some (.u64 x) ∧ MV.data kk = some (.u64 y) ∧
    BlockEnc a b (if kk < k then j + 1 else j) kk x y

/-- Locals and arrays that stay fixed during the main loop. -/
def Frame (nb : Nat) (PEQ : Buf) (st : State) : Prop :=
  st.locals "nb" = some (.u64 (BitVec.ofNat 64 nb)) ∧
  st.locals "last" = some (.u64 (BitVec.ofNat 64 (nb - 1))) ∧
  st.locals "lb" = some (.u64 (BitVec.ofNat 64 ((a.length - 1) % 64))) ∧
  st.arrs "a" = some (DP.bytes a) ∧ st.arrs "b" = some (DP.bytes b) ∧ st.arrs "peq" = some PEQ

/-- Invariant of the block loop of column `j` (before block `k`). -/
def BInv (nb : Nat) (PEQ : Buf) (j k : Nat) (st : State) : Prop :=
  Frame a b nb PEQ st ∧
  st.locals "base" = some (.u64 (BitVec.ofNat 64 ((b[j]?.map BitVec.toNat).getD 0 * nb))) ∧
  st.locals "score" = some (.u64 (BitVec.ofNat 64 (dpMat a b a.length j))) ∧
  st.locals "hp" = some (.u64 (bit0 64 (decide (dh a b j (64 * k) = 1)))) ∧
  st.locals "hn" = some (.u64 (bit0 64 (decide (dh a b j (64 * k) = -1)))) ∧
  ∃ PV MV, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ VecOK a b nb j k PV MV

end

theorem Frame.mono {a b : List (BitVec 8)} {nb : Nat} {PEQ : Buf} {st st' : State}
    (hl : ∀ y ∈ ["nb", "last", "lb"], st'.locals y = st.locals y)
    (ha : ∀ y ∈ ["a", "b", "peq"], st'.arrs y = st.arrs y) (h : Frame a b nb PEQ st) :
    Frame a b nb PEQ st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl ha
  exact ⟨hl.1 ▸ h1, hl.2.1 ▸ h2, hl.2.2 ▸ h3, ha.1 ▸ h4, ha.2.1 ▸ h5, ha.2.2 ▸ h6⟩

theorem Frame.setLocal {a b : List (BitVec 8)} {nb : Nat} {PEQ : Buf} {st : State} {x : String} {v : Val}
    (hx : x ∉ ["nb", "last", "lb"]) (h : Frame a b nb PEQ st) : Frame a b nb PEQ (st.setLocal x v) := by
  refine Frame.mono (st := st) (fun y hy => ?_) (fun y _ => by simp) h
  have : y ≠ x := by rintro rfl; exact hx hy
  simp [this]

/-- Parameters of a run, and the bounds they satisfy. -/
structure Params (a b : List (BitVec 8)) (nb : Nat) : Prop where
  pos : 0 < a.length
  nb_eq : nb = (a.length - 1) / 64 + 1
  bound : a.length + b.length < 2 ^ 60

theorem Params.nb_pos {a b : List (BitVec 8)} {nb : Nat} (P : Params a b nb) : 0 < nb := by
  rw [P.nb_eq]; omega

theorem Params.last_le {a b : List (BitVec 8)} {nb : Nat} (P : Params a b nb) : 64 * (nb - 1) < a.length := by
  have := P.pos; rw [P.nb_eq]; simp; omega

theorem Params.full {a b : List (BitVec 8)} {nb : Nat} (P : Params a b nb) {k : Nat} (hk : k < nb - 1) :
    64 * k + 64 ≤ a.length := by
  have := P.pos; rw [P.nb_eq] at hk; simp at hk; omega

theorem Params.nb_lt {a b : List (BitVec 8)} {nb : Nat} (P : Params a b nb) : 256 * nb < 2 ^ 63 := by
  have := P.pos; have := P.bound; rw [P.nb_eq]; omega

/-- `blockStep_correct` specialised to the encodings. -/
theorem block_enc (a b : List (BitVec 8)) (nb : Nat) (P : Params a b nb) (j k : Nat) (hj : j < b.length)
    (hk : k < nb) (x y eqv : BitVec 64) (hxy : BlockEnc a b j k x y)
    (heq : ∀ t (_ : t < 64) (hm : 64 * k + t < a.length), eqv.getLsbD t = decide ((a[64 * k + t]'hm).toNat = b[j].toNat)) :
    let o := blockStep x y eqv (decide (dh a b j (64 * k) = 1)) (decide (dh a b j (64 * k) = -1))
    BlockEnc a b (j + 1) k o.pv o.mv ∧
    ∀ t < 64, 64 * k + t < a.length →
      o.ph.getLsbD t = decide (dh a b j (64 * k + t + 1) = 1) ∧
      o.mh.getLsbD t = decide (dh a b j (64 * k + t + 1) = -1) := by
  intro o
  have hlast := P.last_le
  have hkm : 64 * k < a.length := by have : k ≤ nb - 1 := by omega
                                     omega
  let v := min 64 (a.length - 64 * k)
  have H := blockStep_correct a b (by decide : 0 < 64) x y eqv _ _ j (64 * k) v (by omega) (by omega) hj
    (fun t ht => (hxy t (by omega) (by omega)).1) (fun t ht => (hxy t (by omega) (by omega)).2)
    (fun t ht => by rw [heq t (by omega) (by omega)]; simp [BitVec.toNat_inj]) rfl rfl
  refine ⟨fun t ht hm => ?_, fun t ht hm => ?_⟩
  · have := H t (by omega); exact ⟨this.2.2.1, this.2.2.2⟩
  · have := H t (by omega); exact ⟨this.1, this.2.1⟩

end LeanHPC.Kernels.Myers

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec

theorem base_val (b : List (BitVec 8)) (j : Nat) (hj : j < b.length) :
    (b[j]?.map BitVec.toNat).getD 0 = b[j].toNat := by
  simp [List.getElem?_eq_getElem hj]

theorem ofNat_add_toNat (x y : Nat) (h : x + y < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat = x + y := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (show y < 2^64 by omega),
    Nat.mod_eq_of_lt h]

/-- One iteration of the block loop (a full block `k < nb - 1`), with the
horizontal delta word of the block and the frame. -/
theorem fullBlock_step' (a b : List (BitVec 8)) (nb : Nat) (P : Params a b nb) (PEQ : Buf)
    (hPEQ : PeqOK a nb PEQ) (j k : Nat) (hj : j < b.length) (hk : k < nb - 1) (st : State)
    (hI : BInv a b nb PEQ j k st) :
    ∃ st', exec fullBlockStmt (st.setLocal "k" (.u64 (BitVec.ofNat 64 k))) = some st' ∧
      BInv a b nb PEQ j (k + 1) st' ∧
      (∃ ph : BitVec 64, st'.locals "ph" = some (.u64 ph) ∧
        ∀ t < 64, 64 * k + t < a.length → ph.getLsbD t = decide (dh a b j (64 * k + t + 1) = 1)) ∧
      (∀ y, y ∉ ["pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp", "hp", "hn"] →
        st'.locals y = (st.setLocal "k" (.u64 (BitVec.ofNat 64 k))).locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → st'.arrs y = st.arrs y) := by
  obtain ⟨hF, hbase, hscore, hhp, hhn, PV, MV, hpv, hmv, hPVe, hMVe, hPVs, hMVs, hblk⟩ := hI
  have hnb := P.nb_lt
  have hfull := P.full hk
  obtain ⟨x, y, hx, hy, henc⟩ := hblk k (by omega)
  simp only [Nat.lt_irrefl, ite_false] at henc
  obtain ⟨hPe, hPs, hPd⟩ := hPEQ
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc k (by omega)
  rw [base_val b j hj] at hbase
  have hidx := idx_lt hc (show k < nb by omega)
  have eidx : (BitVec.ofNat 64 (b[j].toNat * nb) + BitVec.ofNat 64 k).toNat = b[j].toNat * nb + k :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := block_enc a b nb P j k hj (by omega) x y eqv henc heqb
  obtain ⟨st1, hx1, hpv1, hmv1, hph1, hmh1, hloc1, harr1⟩ :=
    blockStmt_exec (st.setLocal "k" (.u64 (BitVec.ofNat 64 k))) "k" k (by omega) (by simp) PV MV PEQ x y eqv
      (BitVec.ofNat 64 (b[j].toNat * nb)) (decide (dh a b j (64 * k) = 1)) (decide (dh a b j (64 * k) = -1)) (by simp) (by simp [hpv]) (by simp [hmv]) (by simp [hF.2.2.2.2.2])
      (by simp [hbase]) (by simp [hhp]) (by simp [hhn]) (by omega) (by omega) hPVe hMVe hx hy
      (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  -- the two propagation assignments
  generalize blockStep x y eqv (decide (dh a b j (64 * k) = 1)) (decide (dh a b j (64 * k) = -1)) = o
    at hbo hho hpv1 hmv1 hph1 hmh1
  have e63 : (BitVec.ofNat 64 63).toNat = 63 := rfl
  have hph63 := (hho 63 (by omega) (by omega)).1
  have hmh63 := (hho 63 (by omega) (by omega)).2
  rw [show 64 * k + 63 + 1 = 64 * (k + 1) by omega] at hph63 hmh63
  have E2 : exec ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63)))) st1 =
      some (st1.setLocal "hp" (.u64 (bit0 64 (decide (dh a b j (64 * (k + 1)) = 1))))) := by
    apply exec_assign_of
    simp only [eval_bin, eval_var, eval_lit, hph1, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, ite_false, e63, Nat.reduceLT, ite_true, Option.map_some]
    rw [shr63_eq, hph63]
  have E3 : exec ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63))))
      (st1.setLocal "hp" (.u64 (bit0 64 (decide (dh a b j (64 * (k + 1)) = 1))))) =
      some ((st1.setLocal "hp" (.u64 (bit0 64 (decide (dh a b j (64 * (k + 1)) = 1))))).setLocal "hn"
        (.u64 (bit0 64 (decide (dh a b j (64 * (k + 1)) = -1))))) := by
    apply exec_assign_of
    simp only [eval_bin, eval_var, eval_lit, State.setLocal_locals, String.reduceEq, ite_false, hmh1,
      Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true, e63, Nat.reduceLT, ite_true,
      Option.map_some]
    rw [shr63_eq, hmh63]
  refine ⟨(st1.setLocal "hp" (.u64 (bit0 64 (decide (dh a b j (64 * (k + 1)) = 1))))).setLocal "hn"
        (.u64 (bit0 64 (decide (dh a b j (64 * (k + 1)) = -1)))), ?_, ?_⟩
  · show exec (.seq (blockStmt (.var "k")) (.seq ("hp" ::= .bin .shr (.var "ph") (.lit (.u64 (BitVec.ofNat 64 63))))
      ("hn" ::= .bin .shr (.var "mh") (.lit (.u64 (BitVec.ofNat 64 63)))))) _ = _
    rw [exec_seq_of hx1, exec_seq_of E2, E3]
  refine ⟨?_, ⟨o.ph, by simp [hph1], fun t ht hm => (hho t ht hm).1⟩, fun y hy => ?_, fun y h1 h2 => ?_⟩
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [State.setLocal_locals, hy.2.2.2.2.2.2.2.2.2.2, hy.2.2.2.2.2.2.2.2.2.1, ite_false]
    exact hloc1 y (by simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2.1,
      hy.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.1])
  · simp only [State.setLocal_arrs]; rw [harr1 y h1 h2]; simp
  · have L : ∀ z ∈ ["nb", "last", "lb", "base", "score"], st1.locals z = st.locals z := by
      intro z hz
      rw [hloc1 z (by simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp)]
      have : z ≠ "k" := by simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
      simp [this]
    have A : ∀ z ∈ ["a", "b", "peq"], st1.arrs z = st.arrs z := by
      intro z hz
      rw [harr1 z (by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)
        (by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)]
      simp
    refine ⟨?_, ?_, ?_, by simp, by simp, PV.write k (.u64 o.pv), MV.write k (.u64 o.mv), ?_, ?_,
      by simpa using hPVe, by simpa using hMVe, by simpa using hPVs, by simpa using hMVs, ?_⟩
    · apply Frame.setLocal (by simp); apply Frame.setLocal (by simp)
      exact Frame.mono (fun z hz => L z (by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)) A hF
    · simp; rw [L "base" (by simp), base_val b j hj]; exact hbase
    · simp; rw [L "score" (by simp)]; exact hscore
    · simpa using hpv1
    · simpa using hmv1
    · intro kk hkk
      by_cases hkk' : kk = k
      · subst hkk'
        refine ⟨o.pv, o.mv, by simp, by simp, ?_⟩
        simpa using hbo
      · obtain ⟨x', y', hx', hy', henc'⟩ := hblk kk hkk
        refine ⟨x', y', by simp [hkk', hx'], by simp [hkk', hy'], ?_⟩
        have : (kk < k + 1) ↔ (kk < k) := by omega
        simpa [this] using henc'

/-- One iteration of the block loop (a full block `k < nb - 1`). -/
theorem fullBlock_step (a b : List (BitVec 8)) (nb : Nat) (P : Params a b nb) (PEQ : Buf)
    (hPEQ : PeqOK a nb PEQ) (j k : Nat) (hj : j < b.length) (hk : k < nb - 1) (st : State)
    (hI : BInv a b nb PEQ j k st) :
    ∃ st', exec fullBlockStmt (st.setLocal "k" (.u64 (BitVec.ofNat 64 k))) = some st' ∧
      BInv a b nb PEQ j (k + 1) st' := by
  obtain ⟨st', h1, h2, -⟩ := fullBlock_step' a b nb P PEQ hPEQ j k hj hk st hI
  exact ⟨st', h1, h2⟩

/-- Invariant of the main (column) loop before column `j`. -/
def ColInv (a b : List (BitVec 8)) (nb : Nat) (PEQ : Buf) (j : Nat) (st : State) : Prop :=
  Frame a b nb PEQ st ∧
  st.locals "score" = some (.u64 (BitVec.ofNat 64 (dpMat a b a.length j))) ∧
  ∃ PV MV, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ VecOK a b nb j 0 PV MV

theorem ofNat_mul64 (x y : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

/-- The score update: `D(m, j+1) = D(m, j) + dh`. -/
theorem score_update (a b : List (BitVec 8)) (j : Nat) (hj : j < b.length) (hb : a.length + b.length < 2 ^ 60) :
    BitVec.ofNat 64 (dpMat a b a.length j) + bit0 64 (decide (dh a b j a.length = 1)) -
      bit0 64 (decide (dh a b j a.length = -1)) = BitVec.ofNat 64 (dpMat a b a.length (j + 1)) := by
  have hd := dh_bounds a b j a.length (Nat.le_refl _) hj
  have hle := dpMat_le a b a.length (j + 1)
  have hle' := dpMat_le a b a.length j
  have e : (dpMat a b a.length (j + 1) : Int) = dpMat a b a.length j + dh a b j a.length := by
    simp only [dh, D]; omega
  apply BitVec.eq_of_toNat_eq
  have h1 : dpMat a b a.length j < 2 ^ 64 := by omega
  have h2 : dpMat a b a.length (j + 1) < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_bit0, toNat_bit0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have : dh a b j a.length = -1 ∨ dh a b j a.length = 0 ∨ dh a b j a.length = 1 := by omega
  rcases this with h | h | h <;> simp [h] <;> omega

/-- One column of the main loop. -/
theorem column_step (a b : List (BitVec 8)) (nb : Nat) (P : Params a b nb) (PEQ : Buf)
    (hPEQ : PeqOK a nb PEQ) (j : Nat) (hj : j < b.length) (st : State) (hI : ColInv a b nb PEQ j st) :
    ∃ st', exec columnStmt (st.setLocal "j" (.u64 (BitVec.ofNat 64 j))) = some st' ∧
      ColInv a b nb PEQ (j + 1) st' := by
  obtain ⟨hF, hscore, PV, MV, hpv, hmv, hV⟩ := hI
  have hnb := P.nb_lt
  have hnb0 := P.nb_pos
  have hlast := P.last_le
  have hbd := P.bound
  -- the three setup assignments
  let st0 := st.setLocal "j" (.u64 (BitVec.ofNat 64 j))
  let st1 := st0.setLocal "base" (.u64 (BitVec.ofNat 64 (b[j].toNat * nb)))
  let st2 := st1.setLocal "hp" (.u64 (bit0 64 (decide (dh a b j (64 * 0) = 1))))
  let st3 := st2.setLocal "hn" (.u64 (bit0 64 (decide (dh a b j (64 * 0) = -1))))
  have ej : j % 18446744073709551616 = j := Nat.mod_eq_of_lt (by omega)
  have E1 : exec ("base" ::= .bin .mul (.cast .u64 (.load "b" (.var "j"))) (.var "nb")) st0 = some st1 := by
    apply exec_assign_of
    simp [st0, eval_load_eq, hF.2.2.2.2.1, hF.1, DP.bytes, Buf.ofList, ej, hj, evalCast, Val.ofNat, Val.toNat,
      evalBin, binBV, BinOp.isCmp, arithBV]
    rw [← ofNat_mul64]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have E2 : exec ("hp" ::= .lit (.u64 (BitVec.ofNat 64 1))) st1 = some st2 := by
    apply exec_assign_of; simp [dh_zero a b j hj]; rfl
  have E3 : exec ("hn" ::= .lit (.u64 (BitVec.ofNat 64 0))) st2 = some st3 := by
    apply exec_assign_of; simp [dh_zero a b j hj]; rfl
  have hB0 : BInv a b nb PEQ j 0 st3 := by
    refine ⟨?_, by simp [st3, st2, st1, base_val b j hj], by simp [st3, st2, st1, st0, hscore], by simp [st3, st2],
      by simp [st3], PV, MV, by simp [st3, st2, st1, st0, hpv], by simp [st3, st2, st1, st0, hmv], hV⟩
    exact Frame.setLocal (by simp) (Frame.setLocal (by simp) (Frame.setLocal (by simp)
      (Frame.setLocal (by simp) hF)))
  -- the loop over the full blocks
  obtain ⟨S, hBS, hxS⟩ := exec_for0 (Inv := BInv a b nb PEQ j) (n := nb - 1) (st := st3) (i := "k")
    (hi := .var "last") (body := fullBlockStmt) (by omega) (by simpa using hB0.1.2.1)
    (fun k st hk hinv => fullBlock_step a b nb P PEQ hPEQ j k hj hk st hinv) hB0
  -- the last block
  obtain ⟨hFS, hbaseS, hscoreS, hhpS, hhnS, PVS, MVS, hpvS, hmvS, hPVe, hMVe, hPVs, hMVs, hblk⟩ := hBS
  let S' := S.setLocal "k" (.u64 (BitVec.ofNat 64 (nb - 1)))
  obtain ⟨x, y, hx, hy, henc⟩ := hblk (nb - 1) (by omega)
  simp only [Nat.lt_irrefl, ite_false] at henc
  obtain ⟨hPe, hPs, hPd⟩ := hPEQ
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc (nb - 1) (by omega)
  rw [base_val b j hj] at hbaseS
  have hidx := idx_lt hc (show nb - 1 < nb by omega)
  have eidx : (BitVec.ofNat 64 (b[j].toNat * nb) + BitVec.ofNat 64 (nb - 1)).toNat = b[j].toNat * nb + (nb - 1) :=
    ofNat_add_toNat _ _ (by omega)
  obtain ⟨hbo, hho⟩ := block_enc a b nb P j (nb - 1) hj (by omega) x y eqv henc heqb
  obtain ⟨S2, hx2, hpv2, hmv2, hph2, hmh2, hloc2, harr2⟩ :=
    blockStmt_exec S' "last" (nb - 1) (by omega) (by simp) PVS MVS PEQ x y eqv
      (BitVec.ofNat 64 (b[j].toNat * nb)) (decide (dh a b j (64 * (nb - 1)) = 1))
      (decide (dh a b j (64 * (nb - 1)) = -1)) (by simp [S', hFS.2.1]) (by simp [S', hpvS]) (by simp [S', hmvS])
      (by simp [S', hFS.2.2.2.2.2]) (by simp [S', hbaseS]) (by simp [S', hhpS]) (by simp [S', hhnS])
      (by omega) (by omega) hPVe hMVe hx hy (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  generalize blockStep x y eqv (decide (dh a b j (64 * (nb - 1)) = 1)) (decide (dh a b j (64 * (nb - 1)) = -1)) = o
    at hbo hho hpv2 hmv2 hph2 hmh2
  -- the score bit
  have hlb : 64 * (nb - 1) + (a.length - 1) % 64 = a.length - 1 := by rw [P.nb_eq]; simp; omega
  have hphl := (hho ((a.length - 1) % 64) (by omega) (by omega)).1
  have hmhl := (hho ((a.length - 1) % 64) (by omega) (by omega)).2
  rw [show 64 * (nb - 1) + (a.length - 1) % 64 + 1 = a.length by omega] at hphl hmhl
  have elb : (BitVec.ofNat 64 ((a.length - 1) % 64)).toNat = (a.length - 1) % 64 := by
    simp; omega
  have hS2score : S2.locals "score" = some (.u64 (BitVec.ofNat 64 (dpMat a b a.length j))) := by
    rw [hloc2 "score" (by simp)]; simp [S', hscoreS]
  have hS2lb : S2.locals "lb" = some (.u64 (BitVec.ofNat 64 ((a.length - 1) % 64))) := by
    rw [hloc2 "lb" (by simp)]; simp [S', hFS.2.2.1]
  have E4 : exec scoreStmt S2 = some (S2.setLocal "score" (.u64 (BitVec.ofNat 64 (dpMat a b a.length (j + 1))))) := by
    apply exec_assign_of
    simp only [DSL.sub_def, DSL.add_def, DSL.and_def, DSL.shr_def, DSL.v_def, DSL.ofNat_def, eval_bin, eval_var,
      eval_lit, hS2score, hS2lb, hph2, hmh2, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, ite_false, elb, Option.map_some, show (a.length - 1) % 64 < 64 by omega, ite_true]
    rw [shr_and_one, shr_and_one, hphl, hmhl, score_update a b j hj hbd]
  refine ⟨S2.setLocal "score" (.u64 (BitVec.ofNat 64 (dpMat a b a.length (j + 1)))), ?_, ?_⟩
  · simp only [columnStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.cast_def, DSL.ld_def,
      DSL.mul_def, DSL.v_def, DSL.ofNat_def, DSL.for_def]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of hxS, exec_seq_of hx2, E4]
  · refine ⟨?_, by simp, PVS.write (nb - 1) (.u64 o.pv), MVS.write (nb - 1) (.u64 o.mv), ?_, ?_,
      by simpa using hPVe, by simpa using hMVe, by simpa using hPVs, by simpa using hMVs, ?_⟩
    · apply Frame.setLocal (by simp)
      refine Frame.mono (st := S') (fun z hz => hloc2 z (by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp))
        (fun z hz => harr2 z (by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)
          (by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)) ?_
      exact Frame.setLocal (by simp) hFS
    · simpa [hloc2] using hpv2
    · simpa [hloc2] using hmv2
    · intro kk hkk
      by_cases hkk' : kk = nb - 1
      · subst hkk'
        exact ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo⟩
      · obtain ⟨x', y', hx', hy', henc'⟩ := hblk kk hkk
        refine ⟨x', y', by simp [hkk', hx'], by simp [hkk', hy'], ?_⟩
        have : kk < nb - 1 := by omega
        simpa [this] using henc'

end LeanHPC.Kernels.Myers
