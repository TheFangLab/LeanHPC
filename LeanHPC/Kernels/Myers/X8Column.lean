/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the lane-parallel Myers kernel: one column

`x8Column_step`: executing `x8ColumnStmt` for character `b[j]` advances all
eight lanes from column `j` to column `j + 1` and updates every score
`res[l]` from `D_l(m, j)` to `D_l(m, j + 1)`.
-/
import LeanHPC.Kernels.Myers.X8Lane

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

theorem x_addv {st : State} {e₁ e₂ : Expr} {x y : BitVec 64} (h₁ : eval st e₁ = some (.u64 x))
    (h₂ : eval st e₂ = some (.u64 y)) : eval st (.bin .add e₁ e₂) = some (.u64 (x + y)) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, arithBV]

theorem x_subv {st : State} {e₁ e₂ : Expr} {x y : BitVec 64} (h₁ : eval st e₁ = some (.u64 x))
    (h₂ : eval st e₂ = some (.u64 y)) : eval st (.bin .sub e₁ e₂) = some (.u64 (x - y)) := by
  simp [h₁, h₂, evalBin, binBV, BinOp.isCmp, arithBV]

theorem x_bit {st : State} {e : Expr} {w : BitVec 64} {s : Nat} (he : eval st e = some (.u64 w))
    (hs : st.locals "lb" = some (N64 s)) (hs64 : s < 64) :
    eval st (.bin .band (.bin .shr e (.var "lb")) (.lit (N64 1))) = some (.u64 (bit0 64 (w.getLsbD s))) := by
  simp only [eval_bin, he, eval_var, hs, eval_lit, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
    Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), hs64,
    ite_true, Option.map_some]
  rw [shr_and_one]

section
variable (a b : List (BitVec 8)) (m : Nat)

/-- Invariant of the block loop of column `j` (before block `k`). -/
def XBInv (nb : Nat) (PEQ : Buf) (j k : Nat) (st : State) : Prop :=
  XCore a b m nb PEQ j (fun _ => k) st

/-- Invariant of the main loop before column `j`. -/
def XColInv (nb : Nat) (PEQ : Buf) (j : Nat) (st : State) : Prop :=
  XFrame a b m nb PEQ st ∧
  ∃ PV MV HV RES, st.arrs "pv" = some PV ∧ st.arrs "mv" = some MV ∧ st.arrs "hv" = some HV ∧
    st.arrs "res" = some RES ∧ XBufs nb PV MV HV RES ∧
    (∀ l < 8, LBlocks a b m nb j 0 l PV MV) ∧ ResAt a b m (fun _ => j) RES

end

theorem XCore.kf {a b : List (BitVec 8)} {m nb : Nat} {PEQ : Buf} {j : Nat} {kf kf' : Nat → Nat} {st : State}
    (h : XCore a b m nb PEQ j kf st) (hk : ∀ l < 8, kf l = kf' l) : XCore a b m nb PEQ j kf' st := by
  obtain ⟨hF, hb, PV, MV, HV, RES, h1, h2, h3, h4, hB, hL, hR⟩ := h
  exact ⟨hF, hb, PV, MV, HV, RES, h1, h2, h3, h4, hB, fun l hl => hk l hl ▸ hL l hl, hR⟩

theorem XFrame.setLocal {a b : List (BitVec 8)} {m nb : Nat} {PEQ : Buf} {st : State} {x : String} {v : Val}
    (hx : x ∉ ["m", "nb", "lb"]) (h : XFrame a b m nb PEQ st) : XFrame a b m nb PEQ (st.setLocal x v) := by
  refine XFrame.mono (st := st) (fun y hy => ?_) (fun y _ => by simp) h
  have : y ≠ x := by rintro rfl; exact hx hy
  simp [this]

theorem XCore.setLocal {a b : List (BitVec 8)} {m nb : Nat} {PEQ : Buf} {j : Nat} {kf : Nat → Nat} {st : State}
    {x : String} {v : Val} (hx : x ∉ ["m", "nb", "lb", "base"]) (h : XCore a b m nb PEQ j kf st) :
    XCore a b m nb PEQ j kf (st.setLocal x v) := by
  obtain ⟨hF, hb, PV, MV, HV, RES, h1, h2, h3, h4, hB, hL, hR⟩ := h
  have hxb : x ≠ "base" := by rintro rfl; simp at hx
  have hx' : x ∉ ["m", "nb", "lb"] := fun h => hx (by simp at h ⊢; rcases h with h | h | h <;> simp [h])
  exact ⟨XFrame.setLocal hx' hF, by simp [Ne.symm hxb, hb], PV, MV, HV, RES,
    by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, hB, hL, hR⟩

/-- One block (all eight lanes). -/
theorem x8Block_step {a b : List (BitVec 8)} {m nb : Nat} (P : XParams a b m nb) (PEQ : Buf)
    (hPEQ : PeqX a m nb PEQ) (j k : Nat) (hj : j < b.length) (hk : k < nb) (st : State)
    (hI : XBInv a b m nb PEQ j k st) :
    ∃ st', exec x8BlockStmt (st.setLocal "k" (N64 k)) = some st' ∧ XBInv a b m nb PEQ j (k + 1) st' := by
  have hnbl := P.nb_lt
  let S0 := st.setLocal "k" (N64 k)
  let S1 := S0.setLocal "kk" (N64 (8 * k))
  have E1 : exec ("kk" ::= DSL.v "k" <<< 3) S0 = some S1 := by
    apply exec_assign_of
    have h := ev_shl (st := S0) (x_var (show S0.locals "k" = some (N64 k) by simp [S0])) (s := 3) (by decide)
    rw [show k * 2 ^ 3 = 8 * k by omega] at h
    exact h
  have h0 : XLInv a b m nb PEQ j k 0 S1 :=
    ⟨XCore.setLocal (by simp) (XCore.setLocal (by simp) (XCore.kf hI (fun l _ => by simp))), by simp [S1]⟩
  obtain ⟨S2, hS2, hx2⟩ := exec_for0 (Inv := XLInv a b m nb PEQ j k) (n := 8) (st := S1) (i := "l")
    (hi := (8 : Expr)) (body := laneStmt) (by decide) rfl
    (fun l s hl h => lane_step P PEQ hPEQ j k l hj hk hl s h) h0
  refine ⟨S2.setLocal "l" (N64 8), ?_, ?_⟩
  · simp only [x8BlockStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    rw [exec_seq_of E1]; exact hx2
  · exact XCore.setLocal (by simp) (XCore.kf hS2.1 (fun l hl => by simp [hl]))

/-- One column (all eight lanes). -/
theorem x8Column_step {a b : List (BitVec 8)} {m nb : Nat} (P : XParams a b m nb) (PEQ : Buf)
    (hPEQ : PeqX a m nb PEQ) (j : Nat) (hj : j < b.length) (st : State) (hI : XColInv a b m nb PEQ j st) :
    ∃ st', exec x8ColumnStmt (st.setLocal "j" (N64 j)) = some st' ∧ XColInv a b m nb PEQ (j + 1) st' := by
  obtain ⟨hF, PV, MV, HV, RES, hpv, hmv, hhv, hres, hB, hL, hR⟩ := hI
  have hnbl := P.nb_lt
  have hbd := P.bound
  have hnb0 : 0 < nb := by rw [P.nb_eq]; omega
  have hc : b[j].toNat < 256 := b[j].isLt
  -- base
  let S0 := st.setLocal "j" (N64 j)
  let S1 := S0.setLocal "base" (N64 (8 * (b[j].toNat * nb)))
  have E1 : exec ("base" ::= (DSL.cast .u64 (DSL.ld "b" (DSL.v "j")) * DSL.v "nb") <<< 3) S0 = some S1 := by
    apply exec_assign_of
    have h := ev_shl (st := S0) (ev_mul (x_byte (show S0.arrs "b" = some (DP.bytes b) by simp [S0, hF.2.2.2.2.1])
      (x_var (show S0.locals "j" = some (N64 j) by simp [S0])) hj (by omega))
      (x_var (show S0.locals "nb" = some (N64 nb) by simp [S0, hF.2.1]))) (s := 3) (by decide)
    rw [show b[j].toNat * nb * 2 ^ 3 = 8 * (b[j].toNat * nb) by omega] at h
    exact h
  -- carry initialisation
  let HI := fun (l : Nat) (s : State) => XFrame a b m nb PEQ s ∧
    s.locals "base" = some (N64 (8 * ((b[j]?.map BitVec.toNat).getD 0 * nb))) ∧
    ∃ HV', s.arrs "pv" = some PV ∧ s.arrs "mv" = some MV ∧ s.arrs "hv" = some HV' ∧ s.arrs "res" = some RES ∧
      XBufs nb PV MV HV' RES ∧ (∀ l' < 8, l' < l → LCarry a b m nb j 0 l' HV')
  have hi0 : HI 0 S1 := ⟨XFrame.setLocal (by simp) (XFrame.setLocal (by simp) hF),
    by simp [S1, base_val b j hj], HV, by simp [S1, S0, hpv], by simp [S1, S0, hmv], by simp [S1, S0, hhv],
    by simp [S1, S0, hres], hB, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨S2, ⟨hF2, hbase2, HV2, hpv2, hmv2, hhv2, hres2, hB2, hC2⟩, hx2⟩ := exec_for0 (Inv := HI) (n := 8)
    (st := S1) (i := "l") (hi := (8 : Expr))
    (body := DSL.block [DSL.st "hv" (DSL.v "l") 1, DSL.st "hv" (DSL.v "l" + 8) 0]) (by decide) rfl
    (fun l s hl h => by
      obtain ⟨hFs, hbs, HVs, hpvs, hmvs, hhvs, hress, hBs, hCs⟩ := h
      obtain ⟨hPVe, hMVe, hHVe, hRe, hPVs, hMVs, hHVs, hRs⟩ := hBs
      let s0 := s.setLocal "l" (N64 l)
      let s1 := s0.setArr "hv" (HVs.write l (N64 1))
      let s2 := s1.setArr "hv" ((HVs.write l (N64 1)).write (l + 8) (N64 0))
      have F1 : exec (DSL.st "hv" (DSL.v "l") 1) s0 = some s1 :=
        x_store (by simp [s0, hhvs]) (x_var (by simp [s0])) (ev_lit _ 1) (by omega) (by omega)
          (by simp [Val.ty, hHVe])
      have F2 : exec (DSL.st "hv" (DSL.v "l" + 8) 0) s1 = some s2 :=
        x_store (by simp [s1]) (ev_add (x_var (by simp [s1, s0])) (ev_lit _ 8)) (ev_lit _ 0) (by simp; omega)
          (by omega) (by simp [Val.ty, hHVe])
      refine ⟨s2, by simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one]; rw [exec_seq_of F1, F2], ?_⟩
      refine ⟨XFrame.mono (st := s) (fun y _ => by simp [s2, s1, s0]; intro h; subst h; simp at *)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl <;> simp [s2, s1, s0]) hFs,
        by simp [s2, s1, s0, hbs], (HVs.write l (N64 1)).write (l + 8) (N64 0), by simp [s2, s1, s0, hpvs], by simp [s2, s1, s0, hmvs], by simp [s2],
        by simp [s2, s1, s0, hress],
        ⟨hPVe, hMVe, by simpa using hHVe, hRe, hPVs, hMVs, by simpa using hHVs, hRs⟩, fun l' hl' hll => ?_⟩
      intro _
      by_cases he : l' = l
      · subst he
        have hd1 := dh_zero (lane a m l') b j hj
        simp only [Nat.mul_zero, hd1, decide_true, show (1 : Int) ≠ -1 by decide, decide_false]
        refine ⟨?_, ?_⟩ <;> simp [bit0]
      · obtain ⟨c1, c2⟩ := hCs l' hl' (by omega) hnb0
        exact ⟨by simp [show l' ≠ l + 8 by omega, he, c1], by simp [show l' + 8 ≠ l by omega, he, c2]⟩)
    hi0
  -- the block loop
  have hb0 : XBInv a b m nb PEQ j 0 (S2.setLocal "l" (N64 8)) := by
    refine ⟨XFrame.setLocal (by simp) hF2, by simp [hbase2], PV, MV, HV2, RES, by simpa using hpv2,
      by simpa using hmv2, by simpa using hhv2, by simpa using hres2, hB2, fun l hl => ?_, hR⟩
    exact ⟨hL l hl, hC2 l hl hl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  obtain ⟨S3, hS3, hx3⟩ := exec_for0 (Inv := XBInv a b m nb PEQ j) (n := nb) (st := S2.setLocal "l" (N64 8))
    (i := "k") (hi := .var "nb") (body := x8BlockStmt) (by omega) (by simp [hF2.2.1])
    (fun k s hk h => x8Block_step P PEQ hPEQ j k hj hk s h) hb0
  -- the score updates
  obtain ⟨hF3, -, PV3, MV3, HV3, RES3, hpv3, hmv3, hhv3, hres3, hB3, hL3, hR3⟩ := hS3
  let S3' := S3.setLocal "k" (N64 nb)
  let RI := fun (l : Nat) (s : State) => XFrame a b m nb PEQ s ∧
    ∃ RES', s.arrs "pv" = some PV3 ∧ s.arrs "mv" = some MV3 ∧ s.arrs "hv" = some HV3 ∧ s.arrs "res" = some RES' ∧ RES'.elt = .u64 ∧ RES'.size = RES3.size ∧
      ∀ l' < 8, RES'.data l' = some (N64 (dpMat (lane a m l') b m (if l' < l then j + 1 else j)))
  have hr0 : RI 0 S3' := ⟨XFrame.setLocal (by simp) hF3, RES3, by simp [S3', hpv3], by simp [S3', hmv3],
    by simp [S3', hhv3], by simp [S3', hres3],
    hB3.2.2.2.1, rfl, fun l' hl' => by simpa using hR3 l' hl'⟩
  have hlb : 64 * (nb - 1) + (m - 1) % 64 = m - 1 := by rw [P.nb_eq]; have := P.pos; omega
  obtain ⟨S4, ⟨hF4, RES4, hpv4, hmv4, hhv4, hres4, hRe4, hRs4, hR4⟩, hx4⟩ := exec_for0 (Inv := RI) (n := 8) (st := S3')
    (i := "l") (hi := (8 : Expr))
    (body := DSL.st "res" (DSL.v "l") ((DSL.ld "res" (DSL.v "l") + ((DSL.ld "hv" (DSL.v "l" + 16) >>> DSL.v "lb") &&& 1))
      - ((DSL.ld "hv" (DSL.v "l" + 24) >>> DSL.v "lb") &&& 1))) (by decide) rfl
    (fun l s hl h => by
      obtain ⟨hFs, RESs, hpvs, hmvs, hhvs, hress, hRes, hRss, hRd⟩ := h
      have hRs := hB3.2.2.2.2.2.2.2
      have hHVs := hB3.2.2.2.2.2.2.1
      obtain ⟨-, -, hLL⟩ := hL3 l hl
      obtain ⟨ph, mh, hph, hmh, hbits⟩ := hLL hnb0
      have hlen := lane_length P.len hl
      obtain ⟨b1, b2⟩ := hbits ((m - 1) % 64) (by omega) (by rw [hlb]; have := P.pos; omega)
      rw [hlb, show m - 1 + 1 = m by have := P.pos; omega] at b1 b2
      have SU := score_update (lane a m l) b j hj (by rw [hlen]; omega)
      rw [hlen] at SU
      let s0 := s.setLocal "l" (N64 l)
      have hl0 : s0.locals "l" = some (N64 l) := by simp [s0]
      have hlb0 : s0.locals "lb" = some (N64 ((m - 1) % 64)) := by simp [s0, hFs.2.2.1]
      have ev : eval s0 ((DSL.ld "res" (DSL.v "l") + ((DSL.ld "hv" (DSL.v "l" + 16) >>> DSL.v "lb") &&& 1))
          - ((DSL.ld "hv" (DSL.v "l" + 24) >>> DSL.v "lb") &&& 1)) = some (N64 (dpMat (lane a m l) b m (j + 1))) := by
        have r1 := x_load (st := s0) (arr := "res") (by simp [s0, hress]) (x_var hl0) (by omega) (by omega) (hRd l hl)
        simp only [Nat.lt_irrefl, ite_false] at r1
        have h16 := x_load (st := s0) (arr := "hv") (by simp [s0, hhvs]) (ev_add (x_var hl0) (ev_lit _ 16)) (by omega) (by omega) hph
        have h24 := x_load (st := s0) (arr := "hv") (by simp [s0, hhvs]) (ev_add (x_var hl0) (ev_lit _ 24)) (by omega) (by omega) hmh
        have t := x_subv (x_addv r1 (x_bit h16 hlb0 (by omega))) (x_bit h24 hlb0 (by omega))
        rw [b1, b2, SU] at t
        exact t
      refine ⟨s0.setArr "res" (RESs.write l (N64 (dpMat (lane a m l) b m (j + 1)))),
        x_store (by simp [hress]) (x_var hl0) ev (by omega) (by omega) (by simp [Val.ty, hRes]), ?_⟩
      refine ⟨XFrame.mono (st := s) (fun y _ => by simp [s0]; intro h; subst h; simp at *)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl <;> simp [s0]) hFs,
        RESs.write l (N64 (dpMat (lane a m l) b m (j + 1))), by simp [s0, hpvs], by simp [s0, hmvs],
        by simp [s0, hhvs], by simp, by simpa using hRes, by simpa using hRss, fun l' hl' => ?_⟩
      by_cases he : l' = l
      · subst he; simp
      · have : (l' < l + 1) ↔ (l' < l) := by omega
        simp [he, this, hRd l' hl'])
    hr0
  refine ⟨S4.setLocal "l" (N64 8), ?_, ?_⟩
  · simp only [x8ColumnStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one]
    have hx2' : exec (DSL.for_ "l" 0 8 ((DSL.st "hv" (DSL.v "l") 1).seq (DSL.st "hv" (DSL.v "l" + 8) 0))) S1 =
        some (S2.setLocal "l" (N64 8)) := hx2
    have hx3' : exec (DSL.for_ "k" 0 (DSL.v "nb") x8BlockStmt) (S2.setLocal "l" (N64 8)) =
        some (S3.setLocal "k" (N64 nb)) := hx3
    rw [exec_seq_of E1, exec_seq_of hx2', exec_seq_of hx3']
    exact hx4
  · refine ⟨XFrame.setLocal (by simp) hF4, PV3, MV3, HV3, RES4, by simpa using hpv4, by simpa using hmv4,
      by simpa using hhv4, by simpa using hres4,
      ⟨hB3.1, hB3.2.1, hB3.2.2.1, hRe4, hB3.2.2.2.2.1, hB3.2.2.2.2.2.1, hB3.2.2.2.2.2.2.1, by rw [hRs4]; exact hB3.2.2.2.2.2.2.2⟩,
      fun l hl kk hkk => ?_, fun l hl => by simpa [hl] using hR4 l hl⟩
    · obtain ⟨x, y, hx, hy, he⟩ := (hL3 l hl).1 kk hkk
      exact ⟨x, y, hx, hy, by simpa [hkk] using he⟩

end LeanHPC.Kernels.Myers
