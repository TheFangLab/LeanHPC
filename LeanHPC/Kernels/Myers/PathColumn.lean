/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the path kernel: the recording forward pass

`pathColumn_step`: one column of `lhpc_myers_path` does what `column_step`
does and also records, in slot `j nb + k` of `vh` and `hh`, the vertical delta
word of column `j + 1` and the horizontal delta word between columns `j` and
`j + 1` (`HistOK`).
-/
import LeanHPC.Kernels.Myers.Column
import LeanHPC.Kernels.Myers.PathKernel
import LeanHPC.Kernels.Myers.X8Lane

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

/-- History of the forward pass: slots of columns below `j`, and of column `j` below block `k`. -/
def HistOK (a b : List (BitVec 8)) (nb j k : Nat) (VH HH : Buf) : Prop :=
  VH.elt = .u64 ∧ HH.elt = .u64 ∧ nb * b.length ≤ VH.size ∧ nb * b.length ≤ HH.size ∧
  ∀ jj kk, (jj < j ∨ (jj = j ∧ kk < k)) → kk < nb →
    ∃ x y, VH.data (jj * nb + kk) = some (.u64 x) ∧ HH.data (jj * nb + kk) = some (.u64 y) ∧
      ∀ t < 64, 64 * kk + t < a.length →
        x.getLsbD t = decide (dv a b (jj + 1) (64 * kk + t) = 1) ∧
        y.getLsbD t = decide (dh a b jj (64 * kk + t + 1) = 1)

theorem slot_lt {j n k nb : Nat} (hj : j < n) (hk : k < nb) : j * nb + k < nb * n := by
  have := Nat.mul_le_mul_right nb (show j + 1 ≤ n from hj)
  rw [Nat.succ_mul, Nat.mul_comm n nb] at this; omega

theorem HistOK.write {a b : List (BitVec 8)} {nb j k : Nat} {VH HH : Buf} (h : HistOK a b nb j k VH HH)
    (hk : k < nb) (x y : BitVec 64)
    (hx : ∀ t < 64, 64 * k + t < a.length → x.getLsbD t = decide (dv a b (j + 1) (64 * k + t) = 1))
    (hy : ∀ t < 64, 64 * k + t < a.length → y.getLsbD t = decide (dh a b j (64 * k + t + 1) = 1)) :
    HistOK a b nb j (k + 1) (VH.write (j * nb + k) (.u64 x)) (HH.write (j * nb + k) (.u64 y)) := by
  obtain ⟨h1, h2, h3, h4, hd⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, fun jj kk hjk hkk => ?_⟩
  by_cases he : jj = j ∧ kk = k
  · obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, y, by simp, by simp, fun t ht hm => ⟨hx t ht hm, hy t ht hm⟩⟩
  · have hne : jj * nb + kk ≠ j * nb + k := by
      intro heq
      obtain ⟨e1, e2⟩ := idx_inj hkk hk heq
      exact he ⟨e1, e2⟩
    obtain ⟨x', y', hx', hy', hb'⟩ := hd jj kk (by omega) hkk
    exact ⟨x', y', by simp [hne, hx'], by simp [hne, hy'], hb'⟩

theorem HistOK.next {a b : List (BitVec 8)} {nb j : Nat} {VH HH : Buf} (h : HistOK a b nb j nb VH HH) :
    HistOK a b nb (j + 1) 0 VH HH := by
  obtain ⟨h1, h2, h3, h4, hd⟩ := h
  exact ⟨h1, h2, h3, h4, fun jj kk hjk hkk => hd jj kk (by omega) hkk⟩

theorem BInv.setArr {a b : List (BitVec 8)} {nb : Nat} {PEQ : Buf} {j k : Nat} {st : State} {y : String} {B : Buf}
    (hy : y ∉ ["a", "b", "peq", "pv", "mv"]) (h : BInv a b nb PEQ j k st) : BInv a b nb PEQ j k (st.setArr y B) := by
  obtain ⟨hF, h1, h2, h3, h4, PV, MV, hpv, hmv, hV⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  refine ⟨Frame.mono (fun z _ => by simp) (fun z hz => ?_) hF, by simpa using h1, by simpa using h2,
    by simpa using h3, by simpa using h4, PV, MV, by simp [Ne.symm hy.2.2.2.1, hpv],
    by simp [Ne.symm hy.2.2.2.2, hmv], hV⟩
  simp at hz; rcases hz with rfl | rfl | rfl <;> simp [Ne.symm hy.1, Ne.symm hy.2.1, Ne.symm hy.2.2.1]

section
variable (a b : List (BitVec 8))

/-- Block-loop invariant of the recording forward pass. -/
def PBInv (nb : Nat) (PEQ : Buf) (j k : Nat) (st : State) : Prop :=
  BInv a b nb PEQ j k st ∧ st.locals "hb" = some (N64 (j * nb)) ∧
  ∃ VH HH, st.arrs "vh" = some VH ∧ st.arrs "hh" = some HH ∧ HistOK a b nb j k VH HH

/-- Column-loop invariant of the recording forward pass. -/
def PColInv (nb : Nat) (PEQ : Buf) (j : Nat) (st : State) : Prop :=
  ColInv a b nb PEQ j st ∧ ∃ VH HH, st.arrs "vh" = some VH ∧ st.arrs "hh" = some HH ∧ HistOK a b nb j 0 VH HH

end

/-- One recording full block. -/
theorem pathBlock_step (a b : List (BitVec 8)) (nb : Nat) (P : Params a b nb) (hmem : nb * b.length < 2 ^ 60)
    (PEQ : Buf) (hPEQ : PeqOK a nb PEQ) (j k : Nat) (hj : j < b.length) (hk : k < nb - 1) (st : State)
    (hI : PBInv a b nb PEQ j k st) :
    ∃ st', exec pathBlockStmt (st.setLocal "k" (N64 k)) = some st' ∧ PBInv a b nb PEQ j (k + 1) st' := by
  obtain ⟨hB, hhb, VH, HH, hvh, hhh, hH⟩ := hI
  obtain ⟨S1, hx1, hB1, ⟨ph, hph, hphb⟩, hloc1, harr1⟩ := fullBlock_step' a b nb P PEQ hPEQ j k hj hk st hB
  have hslot := slot_lt hj (show k < nb by omega)
  obtain ⟨-, -, -, -, -, PV1, MV1, hpv1, hmv1, hPVe, hMVe, hPVs, hMVs, hblk⟩ := id hB1
  obtain ⟨x, y, hx, hy, henc⟩ := hblk k (by omega)
  simp only [show k < k + 1 by omega, ite_true] at henc
  have hS1hb : S1.locals "hb" = some (N64 (j * nb)) := by rw [hloc1 "hb" (by simp)]; simp [hhb]
  have hS1k : S1.locals "k" = some (N64 k) := by rw [hloc1 "k" (by simp)]; simp
  have hS1vh : S1.arrs "vh" = some VH := by rw [harr1 "vh" (by simp) (by simp)]; exact hvh
  have hS1hh : S1.arrs "hh" = some HH := by rw [harr1 "hh" (by simp) (by simp)]; exact hhh
  obtain ⟨hVe, hHe, hVs, hHs, hHd⟩ := hH
  let S2 := S1.setArr "vh" (VH.write (j * nb + k) (.u64 x))
  let S3 := S2.setArr "hh" (HH.write (j * nb + k) (.u64 ph))
  have E2 : exec (DSL.st "vh" (DSL.v "hb" + DSL.v "k") (DSL.ld "pv" (DSL.v "k"))) S1 = some S2 :=
    x_store hS1vh (ev_add (x_var hS1hb) (x_var hS1k)) (x_load hpv1 (x_var hS1k) (by omega) (by omega) hx)
      (by omega) (by omega) (by simp [Val.ty, hVe])
  have E3 : exec (DSL.st "hh" (DSL.v "hb" + DSL.v "k") (DSL.v "ph")) S2 = some S3 :=
    x_store (by simp [S2, hS1hh]) (ev_add (x_var (by simp [S2, hS1hb])) (x_var (by simp [S2, hS1k])))
      (x_var (by simp [S2, hph])) (by omega) (by omega) (by simp [Val.ty, hHe])
  refine ⟨S3, ?_, ?_, ?_, VH.write (j * nb + k) (.u64 x), HH.write (j * nb + k) (.u64 ph), by simp [S3, S2],
    by simp [S3], ?_⟩
  · simp only [pathBlockStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of hx1, exec_seq_of E2, E3]
  · exact BInv.setArr (by simp) (BInv.setArr (by simp) hB1)
  · simp [S3, S2, hS1hb]
  · exact HistOK.write ⟨hVe, hHe, hVs, hHs, hHd⟩ (by omega) x ph (fun t ht hm => (henc t ht hm).1) hphb

/-- One recording column. -/
theorem pathColumn_step (a b : List (BitVec 8)) (nb : Nat) (P : Params a b nb) (hmem : nb * b.length < 2 ^ 60)
    (PEQ : Buf) (hPEQ : PeqOK a nb PEQ) (j : Nat) (hj : j < b.length) (st : State)
    (hI : PColInv a b nb PEQ j st) :
    ∃ st', exec pathColumnStmt (st.setLocal "j" (N64 j)) = some st' ∧ PColInv a b nb PEQ (j + 1) st' := by
  obtain ⟨⟨hF, hscore, PV, MV, hpv, hmv, hV⟩, VH, HH, hvh, hhh, hH⟩ := hI
  have hnb := P.nb_lt
  have hnb0 := P.nb_pos
  have hlast := P.last_le
  have hbd := P.bound
  have hc : b[j].toNat < 256 := b[j].isLt
  let st0 := st.setLocal "j" (N64 j)
  let st1 := st0.setLocal "base" (N64 (b[j].toNat * nb))
  let st1' := st1.setLocal "hb" (N64 (j * nb))
  let st2 := st1'.setLocal "hp" (.u64 (bit0 64 (decide (dh a b j (64 * 0) = 1))))
  let st3 := st2.setLocal "hn" (.u64 (bit0 64 (decide (dh a b j (64 * 0) = -1))))
  have E1 : exec ("base" ::= DSL.cast .u64 (DSL.ld "b" (DSL.v "j")) * DSL.v "nb") st0 = some st1 :=
    exec_assign_of (ev_mul (x_byte (show st0.arrs "b" = some (DP.bytes b) by simp [st0, hF.2.2.2.2.1])
      (x_var (show st0.locals "j" = some (N64 j) by simp [st0])) hj (by omega))
      (x_var (show st0.locals "nb" = some (N64 nb) by simp [st0, hF.1])))
  have E1b : exec ("hb" ::= DSL.v "j" * DSL.v "nb") st1 = some st1' :=
    exec_assign_of (ev_mul (x_var (show st1.locals "j" = some (N64 j) by simp [st1, st0]))
      (x_var (show st1.locals "nb" = some (N64 nb) by simp [st1, st0, hF.1])))
  have E2 : exec ("hp" ::= (1 : Expr)) st1' = some st2 := by
    apply exec_assign_of; simp [dh_zero a b j hj]; rfl
  have E3 : exec ("hn" ::= (0 : Expr)) st2 = some st3 := by
    apply exec_assign_of; simp [dh_zero a b j hj]; rfl
  have hB0 : PBInv a b nb PEQ j 0 st3 := by
    refine ⟨⟨?_, by simp [st3, st2, st1', st1, base_val b j hj], by simp [st3, st2, st1', st1, st0, hscore],
      by simp [st3, st2], by simp [st3], PV, MV, by simp [st3, st2, st1', st1, st0, hpv],
      by simp [st3, st2, st1', st1, st0, hmv], hV⟩, by simp [st3, st2, st1'], VH, HH,
      by simp [st3, st2, st1', st1, st0, hvh], by simp [st3, st2, st1', st1, st0, hhh], ?_⟩
    · exact Frame.setLocal (by simp) (Frame.setLocal (by simp) (Frame.setLocal (by simp)
        (Frame.setLocal (by simp) (Frame.setLocal (by simp) hF))))
    · obtain ⟨h1, h2, h3, h4, hd⟩ := hH
      exact ⟨h1, h2, h3, h4, fun jj kk hjk hkk => hd jj kk (by omega) hkk⟩
  -- the loop over the full blocks
  obtain ⟨S, hBS, hxS⟩ := exec_for0 (Inv := PBInv a b nb PEQ j) (n := nb - 1) (st := st3) (i := "k")
    (hi := DSL.v "last") (body := pathBlockStmt) (by omega) (by simpa using hB0.1.1.2.1)
    (fun k s hk h => pathBlock_step a b nb P hmem PEQ hPEQ j k hj hk s h) hB0
  have hxS' : exec (DSL.for_ "k" 0 (DSL.v "last") pathBlockStmt) st3 = some (S.setLocal "k" (N64 (nb - 1))) := hxS
  -- the last block
  obtain ⟨⟨hFS, hbaseS, hscoreS, hhpS, hhnS, PVS, MVS, hpvS, hmvS, hPVe, hMVe, hPVs, hMVs, hblk⟩, hhbS, VHS, HHS,
    hvhS, hhhS, hHS⟩ := hBS
  let S' := S.setLocal "k" (N64 (nb - 1))
  obtain ⟨x, y, hx, hy, henc⟩ := hblk (nb - 1) (by omega)
  simp only [Nat.lt_irrefl, ite_false] at henc
  obtain ⟨hPe, hPs, hPd⟩ := hPEQ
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
  have hx2' : exec (blockStmt (DSL.v "last")) S' = some S2 := hx2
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
  let S3 := S2.setLocal "score" (.u64 (BitVec.ofNat 64 (dpMat a b a.length (j + 1))))
  have E4 : exec scoreStmt S2 = some S3 := by
    apply exec_assign_of
    simp only [DSL.sub_def, DSL.add_def, DSL.and_def, DSL.shr_def, DSL.v_def, DSL.ofNat_def, eval_bin,
      eval_var, eval_lit, hS2score, hS2lb, hph2, hmh2, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
      Bool.false_eq_true, ite_false, elb, Option.map_some, show (a.length - 1) % 64 < 64 by omega, ite_true]
    rw [shr_and_one, shr_and_one, hphl, hmhl, score_update a b j hj hbd]
  -- the two history stores
  have hslot := slot_lt hj (show nb - 1 < nb by omega)
  obtain ⟨hVe, hHe, hVs, hHs, hHd⟩ := hHS
  have hS3hb : S3.locals "hb" = some (N64 (j * nb)) := by
    simp only [S3, State.setLocal_locals, String.reduceEq, ite_false]; rw [hloc2 "hb" (by simp)]; simp [S', hhbS]
  have hS3last : S3.locals "last" = some (N64 (nb - 1)) := by
    simp only [S3, State.setLocal_locals, String.reduceEq, ite_false]; rw [hloc2 "last" (by simp)]; simp [S', hFS.2.1]
  have hS3vh : S3.arrs "vh" = some VHS := by
    simp only [S3, State.setLocal_arrs]; rw [harr2 "vh" (by simp) (by simp)]; simp [S', hvhS]
  have hS3hh : S3.arrs "hh" = some HHS := by
    simp only [S3, State.setLocal_arrs]; rw [harr2 "hh" (by simp) (by simp)]; simp [S', hhhS]
  let S4 := S3.setArr "vh" (VHS.write (j * nb + (nb - 1)) (.u64 o.pv))
  let S5 := S4.setArr "hh" (HHS.write (j * nb + (nb - 1)) (.u64 o.ph))
  have E5 : exec (DSL.st "vh" (DSL.v "hb" + DSL.v "last") (DSL.ld "pv" (DSL.v "last"))) S3 = some S4 :=
    x_store hS3vh (ev_add (x_var hS3hb) (x_var hS3last))
      (x_load (arr := "pv") (B := PVS.write (nb - 1) (.u64 o.pv)) (by simp [S3, hpv2]) (x_var hS3last)
        (by simp; omega) (by omega) (by simp))
      (by omega) (by omega) (by simp [Val.ty, hVe])
  have E6 : exec (DSL.st "hh" (DSL.v "hb" + DSL.v "last") (DSL.v "ph")) S4 = some S5 :=
    x_store (by simp [S4, hS3hh]) (ev_add (x_var (by simp [S4, hS3hb])) (x_var (by simp [S4, hS3last])))
      (x_var (by simp [S4, S3, hph2])) (by omega) (by omega) (by simp [Val.ty, hHe])
  refine ⟨S5, ?_, ⟨?_, by simp [S5, S4, S3], PVS.write (nb - 1) (.u64 o.pv), MVS.write (nb - 1) (.u64 o.mv), ?_, ?_,
      by simpa using hPVe, by simpa using hMVe, by simpa using hPVs, by simpa using hMVs, ?_⟩,
    VHS.write (j * nb + (nb - 1)) (.u64 o.pv), HHS.write (j * nb + (nb - 1)) (.u64 o.ph), by simp [S5, S4],
    by simp [S5], ?_⟩
  · simp only [pathColumnStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1, exec_seq_of E1b, exec_seq_of E2, exec_seq_of E3, exec_seq_of hxS', exec_seq_of hx2',
      exec_seq_of E4, exec_seq_of E5, E6]
  · refine Frame.mono (st := S3) (fun z _ => by simp [S5, S4]) (fun z hz => by
      simp at hz; rcases hz with rfl | rfl | rfl <;> simp [S5, S4]) ?_
    apply Frame.setLocal (by simp)
    refine Frame.mono (st := S') (fun z hz => hloc2 z (by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp))
      (fun z hz => harr2 z (by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)
        (by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)) ?_
    exact Frame.setLocal (by simp) hFS
  · simpa [S5, S4, S3] using hpv2
  · simpa [S5, S4, S3] using hmv2
  · intro kk hkk
    by_cases hkk' : kk = nb - 1
    · subst hkk'
      exact ⟨o.pv, o.mv, by simp, by simp, by simpa using hbo⟩
    · obtain ⟨x', y', hx', hy', henc'⟩ := hblk kk hkk
      refine ⟨x', y', by simp [hkk', hx'], by simp [hkk', hy'], ?_⟩
      have : kk < nb - 1 := by omega
      simpa [this] using henc'
  · have hw := HistOK.write ⟨hVe, hHe, hVs, hHs, hHd⟩ (show nb - 1 < nb by omega) o.pv o.ph
      (fun t ht hm => (hbo t ht hm).1) (fun t ht hm => (hho t ht hm).1)
    rw [show nb - 1 + 1 = nb by omega] at hw
    exact hw.next

end LeanHPC.Kernels.Myers
