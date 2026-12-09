/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of vector expression compilation

Vector operators are interpreted by the *same* functions (`LeanHPC.Vec`) in the
IR and in MiniC, so the proof below does not depend on the operator: one
theorem covers the whole operator table.  The only real work is relating the
IR and MiniC views of a vector load (`vread_rel`) and of a vector store
(`Rel.vstore`).
-/
import LeanHPC.Compiler.ExprCorrect

namespace LeanHPC.Compiler

open IR C Vec

theorem splatTy_width (op : VSplatOp) : (splatTy op).width = op.width := by cases op <;> rfl

/-- The MiniC vector read of a related block is the IR vector read. -/
theorem vread_rel (buf : Buf) (cb : CBlock) (elt : IntTy) (helt : buf.elt = elt) (hcelt : cb.elt = cty elt)
    (hsize : cb.size = buf.size)
    (hdata : ∀ i, i < buf.size → cb.data i = (buf.data i).map (fun v => (v.toNat : Int))) (i : Nat) :
    cb.vread i = buf.vread i := by
  have hv : vlenOf cb.elt = buf.vlen := by simp [vlenOf, Buf.vlen, hcelt, helt, cty_width]
  have hw : cb.elt.width = buf.elt.width := by rw [hcelt, helt, cty_width]
  unfold CBlock.vread Buf.vread
  rw [hv, hw, hsize]
  by_cases hc : i + buf.vlen ≤ buf.size ∧ ∀ j < buf.vlen, (buf.data (i + j)).isSome
  · have hc' : i + buf.vlen ≤ buf.size ∧ ∀ j < buf.vlen, (cb.data (i + j)).isSome :=
      ⟨hc.1, fun j hj => by rw [hdata _ (by omega)]; simpa using hc.2 j hj⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
    congr 1
    apply pack_congr
    intro j hj
    have hj' : j < buf.vlen := hj
    rw [hdata _ (by omega)]
    cases buf.data (i + j) <;> simp
  · have hc' : ¬ (i + buf.vlen ≤ buf.size ∧ ∀ j < buf.vlen, (cb.data (i + j)).isSome) := by
      intro h
      apply hc
      refine ⟨h.1, fun j hj => ?_⟩
      have := h.2 j hj
      rw [hdata _ (by omega)] at this
      simpa using this
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]

/-- **Vector expression compilation is correct**: if an IR vector expression
evaluates to `w`, its compiled form evaluates under MiniC to `w`. -/
theorem compileVExpr_correct {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) :
    ∀ (e : VExpr) (ce : CVExpr) (w : BitVec 256), compileVExpr Γ e = some ce → vcheck Γ e = true →
      veval st e = some w → cveval (cTyEnv Γ) cst ce = some w := by
  intro e
  induction e with
  | var x =>
    intro ce w hc hck hv
    simp only [compileVExpr, Option.some.injEq] at hc; subst hc
    have hΓ : Γ x = some .vec := by simpa [vcheck] using hck
    simp only [veval] at hv
    split at hv
    · rename_i w' hx
      simp at hv; subst hv
      rcases hR.locals x _ hx with ⟨hΓ', -⟩ | ⟨w'', hw, -, henv⟩
      · rw [hΓ] at hΓ'; simp at hΓ'
      · cases hw; simp [cveval, cTyEnv, hΓ, kindC, henv]
    · simp at hv
  | load a i =>
    intro ce w hc hck hv
    simp only [compileVExpr] at hc
    split at hc
    · rename_i elt m hΓ
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨ci, hci, hc⟩ := hc
      simp at hc; subst hc
      have hti : typeOf Γ i = some (.int .u64) := by simpa [vcheck, hΓ] using hck
      obtain ⟨buf, cb, hbuf, helt, hpa, hmem, hcelt, hsize, hdata, -⟩ := hR.arrs a elt m hΓ
      simp only [veval, hbuf, Option.bind_eq_bind, Option.bind_some] at hv
      cases hiv : eval st i with
      | none => simp [hiv] at hv
      | some iv0 =>
        rcases iv0 with _ | _ | _ | iv | _ | _ <;> simp [hiv] at hv
        obtain ⟨_, hci'⟩ := compileExpr_correct hR i ci _ _ hci hti hiv
        simp [cveval, cTyEnv, hΓ, kindC, hpa, hci', hmem, hcelt, tyC, cty,
          vread_rel buf cb elt helt hcelt hsize hdata, hv]
    · simp at hc
  | splat op e =>
    intro ce w hc hck hv
    simp only [compileVExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ce0, hce0, hc⟩ := hc
    simp at hc; subst hc
    have hte : typeOf Γ e = some (.int (splatTy op)) := by simpa [vcheck] using hck
    simp only [veval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨v, hv0, hv⟩ := hv
    split at hv
    · simp at hv; subst hv
      obtain ⟨hty, hce⟩ := compileExpr_correct hR e ce0 _ v hce0 hte hv0
      have hlt : v.toNat < 2 ^ op.width := splatTy_width op ▸ Val.toNat_lt v (splatTy op) hty
      simp [cveval, hce, toBits_natCast hlt]
    · simp at hv
  | un op a iha =>
    intro ce w hc hck hv
    simp only [compileVExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ca, hca, hc⟩ := hc
    simp at hc; subst hc
    simp only [vcheck] at hck
    simp only [veval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨wa, hva, hv⟩ := hv
    simp at hv; subst hv
    simp [cveval, iha ca wa hca hck hva]
  | bin op a b iha ihb =>
    intro ce w hc hck hv
    simp only [compileVExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ca, hca, cb, hcb, hc⟩ := hc
    simp at hc; subst hc
    simp only [vcheck, Bool.and_eq_true] at hck
    simp only [veval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨wa, hva, wb, hvb, hv⟩ := hv
    simp at hv; subst hv
    simp [cveval, iha ca wa hca hck.1 hva, ihb cb wb hcb hck.2 hvb]
  | tern op a b c iha ihb ihc =>
    intro ce w hc hck hv
    simp only [compileVExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ca, hca, cb, hcb, cc, hcc, hc⟩ := hc
    simp at hc; subst hc
    simp only [vcheck, Bool.and_eq_true] at hck
    simp only [veval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨wa, hva, wb, hvb, wc, hvc, hv⟩ := hv
    simp at hv; subst hv
    simp [cveval, iha ca wa hca hck.1.1 hva, ihb cb wb hcb hck.1.2 hvb, ihc cc wc hcc hck.2 hvc]

/-! ## Preservation of the simulation relation by vector statements -/

theorem Rel.setVLocal {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) (x : String) (w : BitVec 256) (hx : Γ x = some .vec) :
    Rel Γ blk (st.setLocal x (.v256 w)) (cst.setVar x (.vec w)) where
  locals := by
    intro y v hy
    by_cases h : y = x
    · subst h; simp at hy; subst hy; exact Or.inr ⟨w, rfl, hx, by simp [CState.setVar]⟩
    · simp [h] at hy
      rcases hR.locals y v hy with ⟨h1, h2⟩ | ⟨w', hw, h1, h2⟩
      · exact Or.inl ⟨h1, by simp [CState.setVar, h, h2]⟩
      · exact Or.inr ⟨w', hw, h1, by simp [CState.setVar, h, h2]⟩
  arrs := by
    intro a elt m ha
    obtain ⟨buf, cb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR.arrs a elt m ha
    have hne : a ≠ x := by intro h; subst h; rw [hx] at ha; cases ha
    exact ⟨buf, cb, by simpa using h1, h2, by simp [CState.setVar, hne, h3], h4, h5, h6, h7, h8⟩
  inj := hR.inj

theorem Rel.vstore {Γ : TyEnv} {blk : String → Nat} {st : IR.State} {cst : CState}
    (hR : Rel Γ blk st cst) (a : String) (elt : IntTy) (m : Bool) (ha : Γ a = some (.array elt m))
    (buf : Buf) (hbuf : st.arrs a = some buf) (cb : CBlock) (hcb : cst.mem (blk a) = some cb)
    (i : Nat) (w : BitVec 256) :
    Rel Γ blk (st.setArr a (buf.vwrite i w)) (cst.setBlock (blk a) (cb.vwrite i w)) where
  locals := by
    intro y v hy
    rcases hR.locals y v hy with ⟨h1, h2⟩ | ⟨w', hw, h1, h2⟩
    · exact Or.inl ⟨h1, by simpa [CState.setBlock] using h2⟩
    · exact Or.inr ⟨w', hw, h1, by simpa [CState.setBlock] using h2⟩
  arrs := by
    intro a' elt' m' ha'
    obtain ⟨buf', cb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR.arrs a' elt' m' ha'
    by_cases h : a' = a
    · subst h
      rw [hbuf] at h1; cases h1; rw [hcb] at h4; cases h4
      have hv : vlenOf cb.elt = buf.vlen := by simp [vlenOf, Buf.vlen, h5, h2, cty_width]
      have hw : cb.elt.width = buf.elt.width := by rw [h5, h2, cty_width]
      refine ⟨buf.vwrite i w, cb.vwrite i w, by simp, by simpa using h2,
        by simpa [CState.setBlock] using h3, by simp [CState.setBlock], by simpa [CBlock.vwrite] using h5,
        by simpa [CBlock.vwrite] using h6, ?_, ?_⟩
      · intro j hj
        simp only [Buf.vwrite_size] at hj
        simp only [CBlock.vwrite, Buf.vwrite, hv]
        split
        · rename_i hji
          have hlt := (lane buf.elt.width w (j - i)).isLt
          simp only [Option.map_some, Val.toNat_ofNat, Nat.mod_eq_of_lt hlt, Option.some.injEq]
          rw [lane_toNat, lane_toNat, hw]
        · exact h7 j hj
      · intro j v hj hv'
        simp only [Buf.vwrite_size] at hj
        simp only [Buf.vwrite] at hv'
        split at hv'
        · simp at hv'; subst hv'; simp [h2]
        · exact h8 j v hj hv'
    · have hne : blk a' ≠ blk a := fun hb => h (hR.inj _ _ _ _ _ _ ha' ha hb)
      exact ⟨buf', cb', by simp [h, h1], h2, by simpa [CState.setBlock] using h3,
        by simp [CState.setBlock, hne, h4], h5, h6, h7, h8⟩
  inj := hR.inj

end LeanHPC.Compiler
