/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the lane-parallel Myers kernel: one lane of one block

The eight lanes share the text `b` and have the patterns `lane a m l`.
Lane `l` keeps its data at interleaved positions:

* blocks: `pv[8k + l]`, `mv[8k + l]` (`LBlocks`, the same encoding `BlockEnc`
  as the scalar kernel);
* incoming horizontal delta of the next block: `hv[l]`, `hv[l+8]` (`LCarry`);
* horizontal deltas of the block just processed: `hv[l+16]`, `hv[l+24]`
  (`LLast`; the last block's bits give the score update).

`lane_step`: executing `laneStmt` for lane `l` of block `k` advances lane `l`
from block `k` to block `k + 1` and leaves the other lanes untouched.
-/
import LeanHPC.Kernels.Myers.X8Kernel
import LeanHPC.Kernels.Myers.Proof
import LeanHPC.IR.NatEval

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

/-! ## Evaluation helpers -/

theorem x_var {st : State} {x : String} {v : Val} (h : st.locals x = some v) : eval st (.var x) = some v := h

theorem x_load {st : State} {arr : String} {e : Expr} {B : Buf} {i : Nat} {w : Val} (hb : st.arrs arr = some B)
    (hi : eval st e = some (N64 i)) (hlt : i < B.size) (hi64 : i < 2 ^ 64) (hd : B.data i = some w) :
    eval st (.load arr e) = some w := by
  rw [eval_load_eq, hb]; simp [hi, Nat.mod_eq_of_lt hi64, hlt, hd]

theorem x_store {st : State} {arr : String} {i e : Expr} {B : Buf} {n : Nat} {w : Val}
    (hb : st.arrs arr = some B) (hi : eval st i = some (N64 n)) (he : eval st e = some w) (hlt : n < B.size)
    (hn : n < 2 ^ 64) (hty : w.ty = .int B.elt) :
    exec (.store arr i e) st = some (st.setArr arr (B.write n w)) := by
  have e1 : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn]
  have := exec_store_of (iv := BitVec.ofNat 64 n) hb hi he (by rw [e1]; exact hlt) hty
  rw [e1] at this; exact this

theorem x_shr63 {st : State} {x : String} {w : BitVec 64} (h : st.locals x = some (.u64 w)) :
    eval st (.bin .shr (.var x) (.lit (N64 63))) = some (.u64 (bit0 64 (w.getLsbD 63))) := by
  have e63 : (BitVec.ofNat 64 63).toNat = 63 := rfl
  simp only [eval_bin, eval_var, eval_lit, h, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
    Bool.false_eq_true, ite_false, e63, Nat.reduceLT, ite_true, Option.map_some]
  rw [shr63_eq]

/-- `cast u64 xs[p]` for a byte array `xs`. -/
theorem x_byte {st : State} {arr : String} {e : Expr} {xs : List (BitVec 8)} {p : Nat}
    (hb : st.arrs arr = some (DP.bytes xs)) (hi : eval st e = some (N64 p)) (hp : p < xs.length) (hp64 : p < 2 ^ 64) :
    eval st (.cast .u64 (.load arr e)) = some (N64 (xs[p].toNat)) := by
  have hl : eval st (.load arr e) = some (.u8 xs[p]) :=
    x_load hb hi (by simp [DP.bytes, Buf.ofList, hp]) hp64 (by simp [DP.bytes, Buf.ofList, hp])
  simp [eval_cast, hl, evalCast, Val.ofNat, Val.toNat]

/-! ## Lanes -/

/-- The pattern of lane `l`: `a[l m .. l m + m)`. -/
def lane (a : List (BitVec 8)) (m l : Nat) : List (BitVec 8) := (a.drop (l * m)).take m

theorem lane_length {a : List (BitVec 8)} {m l : Nat} (ha : a.length = 8 * m) (hl : l < 8) :
    (lane a m l).length = m := by
  have : l * m + m ≤ 8 * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
  simp only [lane, List.length_take, List.length_drop]; omega

theorem lane_getElem {a : List (BitVec 8)} {m l i : Nat} (h : i < (lane a m l).length) :
    (lane a m l)[i] = a[l * m + i]'(by simp only [lane, List.length_take, List.length_drop] at h; omega) := by
  simp [lane]

/-- Parameters of a run of the eight-lane kernel. -/
structure XParams (a b : List (BitVec 8)) (m nb : Nat) : Prop where
  pos : 0 < m
  len : a.length = 8 * m
  nb_eq : nb = (m - 1) / 64 + 1
  bound : m + b.length < 2 ^ 56

theorem XParams.lane {a b : List (BitVec 8)} {m nb l : Nat} (P : XParams a b m nb) (hl : l < 8) :
    Params (lane a m l) b nb :=
  ⟨by rw [lane_length P.len hl]; exact P.pos, by rw [lane_length P.len hl]; exact P.nb_eq,
   by rw [lane_length P.len hl]; have := P.bound; omega⟩

theorem XParams.nb_lt {a b : List (BitVec 8)} {m nb : Nat} (P : XParams a b m nb) : 2048 * nb < 2 ^ 62 := by
  have := P.bound; have := P.pos; rw [P.nb_eq]; omega

section
variable (a b : List (BitVec 8)) (m : Nat)

/-- Lane `l`'s blocks: those below `k` encode column `j + 1`, the others column `j`. -/
def LBlocks (nb j k l : Nat) (PV MV : Buf) : Prop :=
  ∀ kk < nb, ∃ x y, PV.data (8 * kk + l) = some (.u64 x) ∧ MV.data (8 * kk + l) = some (.u64 y) ∧
    BlockEnc (lane a m l) b (if kk < k then j + 1 else j) kk x y

/-- Lane `l`'s incoming horizontal delta for block `k`. -/
def LCarry (nb j k l : Nat) (HV : Buf) : Prop :=
  k < nb → HV.data l = some (.u64 (bit0 64 (decide (dh (lane a m l) b j (64 * k) = 1)))) ∧
    HV.data (l + 8) = some (.u64 (bit0 64 (decide (dh (lane a m l) b j (64 * k) = -1))))

/-- Lane `l`'s horizontal deltas of block `k - 1`. -/
def LLast (j k l : Nat) (HV : Buf) : Prop :=
  0 < k → ∃ ph mh, HV.data (l + 16) = some (.u64 ph) ∧ HV.data (l + 24) = some (.u64 mh) ∧
    ∀ t < 64, 64 * (k - 1) + t < m →
      ph.getLsbD t = decide (dh (lane a m l) b j (64 * (k - 1) + t + 1) = 1) ∧
      mh.getLsbD t = decide (dh (lane a m l) b j (64 * (k - 1) + t + 1) = -1)

/-- Lane `l` has processed blocks `0 … k-1` of column `j`. -/
def LaneOK (nb j k l : Nat) (PV MV HV : Buf) : Prop :=
  LBlocks a b m nb j k l PV MV ∧ LCarry a b m nb j k l HV ∧ LLast a b m j k l HV

/-- The interleaved match table. -/
def PeqX (nb : Nat) (P : Buf) : Prop :=
  P.elt = .u64 ∧ 2048 * nb ≤ P.size ∧
  ∀ c < 256, ∀ k < nb, ∀ l < 8, ∃ x, P.data (8 * (c * nb + k) + l) = some (.u64 x) ∧
    ∀ t (_ : t < 64) (hm : 64 * k + t < (lane a m l).length),
      x.getLsbD t = decide (((lane a m l)[64 * k + t]'hm).toNat = c)

/-- Locals and arrays fixed during the main loop. -/
def XFrame (nb : Nat) (PEQ : Buf) (st : State) : Prop :=
  st.locals "m" = some (N64 m) ∧ st.locals "nb" = some (N64 nb) ∧ st.locals "lb" = some (N64 ((m - 1) % 64)) ∧
  st.arrs "a" = some (DP.bytes a) ∧ st.arrs "b" = some (DP.bytes b) ∧ st.arrs "peq" = some PEQ

/-- Types and sizes of the mutable buffers. -/
def XBufs (nb : Nat) (PV MV HV RES : Buf) : Prop :=
  PV.elt = .u64 ∧ MV.elt = .u64 ∧ HV.elt = .u64 ∧ RES.elt = .u64 ∧
  8 * nb ≤ PV.size ∧ 8 * nb ≤ MV.size ∧ 32 ≤ HV.size ∧ 8 ≤ RES.size

/-- `res[l]` holds `D_l(m, f l)`. -/
def ResAt (f : Nat → Nat) (RES : Buf) : Prop :=
  ∀ l < 8, RES.data l = some (N64 (dpMat (lane a m l) b m (f l)))

/-- State during the block loop of column `j`: lane `l` has done blocks below `kf l`. -/
def XCore (nb : Nat) (PEQ : Buf) (j : Nat) (kf : Nat → Nat) (st : State) : Prop :=
  XFrame a b m nb PEQ st ∧
  st.locals "base" = some (N64 (8 * ((b[j]?.map BitVec.toNat).getD 0 * nb))) ∧
  ∃ PV MV HV RES, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ st.arrs "hv" = some HV ∧
    st.arrs "res" = some RES ∧ XBufs nb PV MV HV RES ∧
    (∀ l < 8, LaneOK a b m nb j (kf l) l PV MV HV) ∧ ResAt a b m (fun _ => j) RES

/-- Invariant of the lane loop of block `k` (before lane `l`). -/
def XLInv (nb : Nat) (PEQ : Buf) (j k l : Nat) (st : State) : Prop :=
  XCore a b m nb PEQ j (fun l' => if l' < l then k + 1 else k) st ∧ st.locals "kk" = some (N64 (8 * k))

end

theorem XFrame.mono {a b : List (BitVec 8)} {m nb : Nat} {PEQ : Buf} {st st' : State}
    (hl : ∀ y ∈ ["m", "nb", "lb"], st'.locals y = st.locals y)
    (ha : ∀ y ∈ ["a", "b", "peq"], st'.arrs y = st.arrs y) (h : XFrame a b m nb PEQ st) :
    XFrame a b m nb PEQ st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl ha
  exact ⟨hl.1 ▸ h1, hl.2.1 ▸ h2, hl.2.2 ▸ h3, ha.1 ▸ h4, ha.2.1 ▸ h5, ha.2.2 ▸ h6⟩

theorem LaneOK.congr {a b : List (BitVec 8)} {m nb j k l : Nat} {PV MV HV PV' MV' HV' : Buf}
    (h : LaneOK a b m nb j k l PV MV HV)
    (hp : ∀ kk < nb, PV'.data (8 * kk + l) = PV.data (8 * kk + l))
    (hm : ∀ kk < nb, MV'.data (8 * kk + l) = MV.data (8 * kk + l))
    (h0 : HV'.data l = HV.data l) (h8 : HV'.data (l + 8) = HV.data (l + 8))
    (h16 : HV'.data (l + 16) = HV.data (l + 16)) (h24 : HV'.data (l + 24) = HV.data (l + 24)) :
    LaneOK a b m nb j k l PV' MV' HV' := by
  obtain ⟨hB, hC, hL⟩ := h
  refine ⟨fun kk hkk => ?_, fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨x, y, hx, hy, he⟩ := hB kk hkk
    exact ⟨x, y, by rw [hp kk hkk, hx], by rw [hm kk hkk, hy], he⟩
  · rw [h0, h8]; exact hC hk
  · rw [h16, h24]; exact hL hk

/-- Writes to lane `l`'s carry words do not touch lane `l'`. -/
theorem hv4_other (HV : Buf) {l l' : Nat} (w0 w8 w16 w24 : Val) (hl : l < 8) (hl' : l' < 8) (hne : l' ≠ l) :
    let HV4 := (((HV.write l w0).write (l + 8) w8).write (l + 16) w16).write (l + 24) w24
    HV4.data l' = HV.data l' ∧ HV4.data (l' + 8) = HV.data (l' + 8) ∧
      HV4.data (l' + 16) = HV.data (l' + 16) ∧ HV4.data (l' + 24) = HV.data (l' + 24) := by
  intro HV4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [HV4, Buf.write_data] <;> (repeat' split) <;> first | rfl | omega

theorem ofNat_shl3 (x : Nat) : BitVec.ofNat 64 x <<< 3 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod, Nat.mul_comm]

/-- One lane of one block. -/
theorem lane_step {a b : List (BitVec 8)} {m nb : Nat} (P : XParams a b m nb) (PEQ : Buf)
    (hPEQ : PeqX a m nb PEQ) (j k l : Nat) (hj : j < b.length) (hk : k < nb) (hl : l < 8) (st : State)
    (hI : XLInv a b m nb PEQ j k l st) :
    ∃ st', exec laneStmt (st.setLocal "l" (N64 l)) = some st' ∧ XLInv a b m nb PEQ j k (l + 1) st' := by
  obtain ⟨⟨hF, hbase, PV, MV, HV, RES, hpv, hmv, hhv, hres, hB, hL, hR⟩, hkk⟩ := hI
  obtain ⟨hPVe, hMVe, hHVe, hRe, hPVs, hMVs, hHVs, hRs⟩ := hB
  have Pl := P.lane hl
  have hnbl := P.nb_lt
  have hlen := lane_length P.len hl
  obtain ⟨hBl, hCl, -⟩ := hL l hl
  simp only [Nat.lt_irrefl, ite_false] at hBl hCl
  obtain ⟨x, y, hx, hy, henc⟩ := hBl k hk
  simp only [Nat.lt_irrefl, ite_false] at henc
  obtain ⟨hhp, hhn⟩ := hCl hk
  obtain ⟨hPe, hPs, hPd⟩ := hPEQ
  rw [base_val b j hj] at hbase
  have hc : b[j].toNat < 256 := b[j].isLt
  obtain ⟨eqv, heqd, heqb⟩ := hPd _ hc k hk l hl
  have hidx0 := idx_lt hc hk
  have hidx : 8 * (b[j].toNat * nb + k) + l < 2048 * nb := by omega
  obtain ⟨hbo, hho⟩ := block_enc (lane a m l) b nb Pl j k hj hk x y eqv henc heqb
  -- the states
  let hpb := decide (dh (lane a m l) b j (64 * k) = 1)
  let hnb' := decide (dh (lane a m l) b j (64 * k) = -1)
  let S0 := st.setLocal "l" (N64 l)
  let S1 := S0.setLocal "idx" (N64 (8 * k + l))
  let S2 := S1.setLocal "hp" (.u64 (bit0 64 hpb))
  let S3 := S2.setLocal "hn" (.u64 (bit0 64 hnb'))
  have E1 : exec ("idx" ::= DSL.v "kk" + DSL.v "l") S0 = some S1 :=
    exec_assign_of (ev_add (x_var (by simp [S0, hkk])) (x_var (by simp [S0])))
  have E2 : exec ("hp" ::= DSL.ld "hv" (DSL.v "l")) S1 = some S2 :=
    exec_assign_of (x_load (by simp [S1, S0, hhv]) (x_var (by simp [S1, S0])) (by omega) (by omega) hhp)
  have E3 : exec ("hn" ::= DSL.ld "hv" (DSL.v "l" + 8)) S2 = some S3 :=
    exec_assign_of (x_load (by simp [S2, S1, S0, hhv]) (ev_add (x_var (by simp [S2, S1, S0])) (ev_lit _ 8))
      (by omega) (by omega) hhn)
  have eidx : (BitVec.ofNat 64 (8 * (b[j].toNat * nb)) + BitVec.ofNat 64 (8 * k + l)).toNat =
      8 * (b[j].toNat * nb + k) + l := by
    rw [ofNat_add_toNat _ _ (by omega)]; omega
  obtain ⟨S4, hx4, hpv4, hmv4, hph4, hmh4, hloc4, harr4⟩ :=
    blockStmt_exec S3 "idx" (8 * k + l) (by omega) (by simp) PV MV PEQ x y eqv
      (BitVec.ofNat 64 (8 * (b[j].toNat * nb))) hpb hnb' (by simp [S3, S2, S1])
      (by simp [S3, S2, S1, S0, hpv]) (by simp [S3, S2, S1, S0, hmv]) (by simp [S3, S2, S1, S0, hF.2.2.2.2.2])
      (by simp [S3, S2, S1, S0, hbase]) (by simp [S3, S2]) (by simp [S3]) (by omega) (by omega) hPVe hMVe hx hy
      (by rw [eidx]; omega) (by rw [eidx]; exact heqd)
  have hx4' : exec (blockStmt (DSL.v "idx")) S3 = some S4 := hx4
  generalize blockStep x y eqv hpb hnb' = o at hbo hho hpv4 hmv4 hph4 hmh4
  have hhv4 : S4.arrs "hv" = some HV := by rw [harr4 "hv" (by simp) (by simp)]; simp [S3, S2, S1, S0, hhv]
  have hl4 : S4.locals "l" = some (N64 l) := by rw [hloc4 "l" (by simp)]; simp [S3, S2, S1, S0]
  let w0 : Val := .u64 (bit0 64 (o.ph.getLsbD 63))
  let w8 : Val := .u64 (bit0 64 (o.mh.getLsbD 63))
  let HV1 := HV.write l w0
  let HV2 := HV1.write (l + 8) w8
  let HV3 := HV2.write (l + 16) (.u64 o.ph)
  let HV4 := HV3.write (l + 24) (.u64 o.mh)
  let S5 := S4.setArr "hv" HV1
  let S6 := S5.setArr "hv" HV2
  let S7 := S6.setArr "hv" HV3
  let S8 := S7.setArr "hv" HV4
  have E5 : exec (DSL.st "hv" (DSL.v "l") (DSL.v "ph" >>> 63)) S4 = some S5 :=
    x_store hhv4 (x_var hl4) (x_shr63 hph4) (by omega) (by omega) (by simp [Val.ty, hHVe, w0])
  have E6 : exec (DSL.st "hv" (DSL.v "l" + 8) (DSL.v "mh" >>> 63)) S5 = some S6 :=
    x_store (by simp [S5, HV1]) (ev_add (x_var (by simp [S5, hl4])) (ev_lit _ 8))
      (x_shr63 (by simp [S5, hmh4])) (by simp [HV1]; omega) (by omega) (by simp [Val.ty, hHVe, w8, HV1])
  have E7 : exec (DSL.st "hv" (DSL.v "l" + 16) (DSL.v "ph")) S6 = some S7 :=
    x_store (by simp [S6, HV2]) (ev_add (x_var (by simp [S6, S5, hl4])) (ev_lit _ 16))
      (x_var (by simp [S6, S5, hph4])) (by simp [HV2, HV1]; omega) (by omega) (by simp [Val.ty, hHVe, HV2, HV1])
  have E8 : exec (DSL.st "hv" (DSL.v "l" + 24) (DSL.v "mh")) S7 = some S8 :=
    x_store (by simp [S7, HV3]) (ev_add (x_var (by simp [S7, S6, S5, hl4])) (ev_lit _ 24))
      (x_var (by simp [S7, S6, S5, hmh4])) (by simp [HV3, HV2, HV1]; omega) (by omega)
      (by simp [Val.ty, hHVe, HV3, HV2, HV1])
  refine ⟨S8, ?_, ?_⟩
  · simp only [laneStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E2, exec_seq_of E3, exec_seq_of hx4', exec_seq_of E5, exec_seq_of E6,
      exec_seq_of E7, E8]
  -- the invariant
  have L : ∀ y ∈ ["m", "nb", "lb", "base", "kk"], S8.locals y = st.locals y := by
    intro y hy
    simp only [S8, S7, S6, S5, State.setArr_locals]
    rw [hloc4 y (by simp at hy ⊢; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp)]
    have h1 : y ≠ "hn" := by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    have h2 : y ≠ "hp" := by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    have h3 : y ≠ "idx" := by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    have h4 : y ≠ "l" := by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    simp [S3, S2, S1, S0, h1, h2, h3, h4]
  have A : ∀ y ∈ ["a", "b", "peq", "res"], S8.arrs y = st.arrs y := by
    intro y hy
    have h1 : y ≠ "hv" := by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp
    simp only [S8, S7, S6, S5, State.setArr_arrs, h1, ite_false]
    rw [harr4 y (by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp)
      (by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp)]
    simp [S3, S2, S1, S0]
  refine ⟨⟨XFrame.mono (fun y hy => L y (by simp at hy ⊢; rcases hy with rfl | rfl | rfl <;> simp))
      (fun y hy => A y (by simp at hy ⊢; rcases hy with rfl | rfl | rfl <;> simp)) hF,
    by rw [L "base" (by simp), base_val b j hj]; exact hbase,
    PV.write (8 * k + l) (.u64 o.pv), MV.write (8 * k + l) (.u64 o.mv), HV4, RES,
    by simpa [S8, S7, S6, S5] using hpv4, by simpa [S8, S7, S6, S5] using hmv4, by simp [S8],
    by rw [A "res" (by simp)]; exact hres,
    ⟨by simpa using hPVe, by simpa using hMVe, by simpa [HV4, HV3, HV2, HV1] using hHVe, hRe,
      by simpa using hPVs, by simpa using hMVs, by simpa [HV4, HV3, HV2, HV1] using hHVs, hRs⟩,
    fun l' hl' => ?_, hR⟩, by rw [L "kk" (by simp)]; exact hkk⟩
  by_cases hll : l' = l
  · subst hll
    simp only [Nat.lt_succ_self, ite_true]
    refine ⟨fun kk hkk => ?_, fun hk1 => ?_, fun _ => ?_⟩
    · by_cases hkk' : kk = k
      · subst hkk'
        exact ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo⟩
      · obtain ⟨x', y', hx', hy', he'⟩ := hBl kk hkk
        have hne : 8 * kk + l' ≠ 8 * k + l' := by omega
        refine ⟨x', y', by rw [Buf.write_data, ite_eq_right_of_eq_false _ _ (eq_false hne), hx'],
          by rw [Buf.write_data, ite_eq_right_of_eq_false _ _ (eq_false hne), hy'], ?_⟩
        have : (kk < k + 1) ↔ (kk < k) := by omega
        simpa [this] using he'
    · have hfull := Pl.full (show k < nb - 1 by omega)
      have h63 := hho 63 (by omega) (by omega)
      rw [show 64 * k + 63 + 1 = 64 * (k + 1) by omega] at h63
      constructor
      · simp only [HV4, HV3, HV2, HV1, Buf.write_data, show l' ≠ l' + 24 by omega, show l' ≠ l' + 16 by omega,
          show l' ≠ l' + 8 by omega, ite_false, ite_true, w0, h63.1]
      · simp only [HV4, HV3, HV2, HV1, Buf.write_data, show l' + 8 ≠ l' + 24 by omega,
          show l' + 8 ≠ l' + 16 by omega, ite_false, ite_true, w8, h63.2]
    · refine ⟨o.ph, o.mh, ?_, by simp [HV4], fun t ht hm => ?_⟩
      · simp [HV4, HV3]
      · rw [show k + 1 - 1 = k by omega]
        exact hho t ht (by rw [hlen]; rw [show k + 1 - 1 = k by omega] at hm; exact hm)
  · have hlt : (l' < l + 1) ↔ (l' < l) := by omega
    simp only [hlt]
    obtain ⟨g0, g8, g16, g24⟩ := hv4_other HV w0 w8 (.u64 o.ph) (.u64 o.mh) hl hl' hll
    refine LaneOK.congr (hL l' hl') (fun kk _ => ?_) (fun kk _ => ?_) g0 g8 g16 g24
    · have hne : 8 * kk + l' ≠ 8 * k + l := by omega
      simp [hne]
    · have hne : 8 * kk + l' ≠ 8 * k + l := by omega
      simp [hne]

end LeanHPC.Kernels.Myers
