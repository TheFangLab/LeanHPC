/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the Myers kernel: building blocks

* BitVec helper facts used by the kernel (bit extraction, index arithmetic);
* `blockStmt_exec`: executing the IR block code computes `Algo.Myers.blockStep`.

The block lemma is proved by stepwise execution with every intermediate value
named (`exec_seq_of`/`exec_assign_of`): substituting the values symbolically
instead makes the proof terms too large for the kernel.
-/
import LeanHPC.Kernels.Myers.Kernel
import LeanHPC.Algo.Myers.Block
import LeanHPC.IR.Logic

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers

/-! ## BitVec facts -/

theorem testBit_one' (i : Nat) : Nat.testBit 1 i = decide (i = 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rfl
  · rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; simp [show i ≠ 0 by omega]

theorem shr63_eq (x : BitVec 64) : x >>> 63 = bit0 64 (x.getLsbD 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, getLsbD_bit0 (by decide)]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show i ≠ 0 by omega]

theorem shr_and_one (x : BitVec 64) (s : Nat) : (x >>> s) &&& BitVec.ofNat 64 1 = bit0 64 (x.getLsbD s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_bit0 (by decide)]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · simp [show i ≠ 0 by omega, BitVec.getLsbD_ofNat, testBit_one']

theorem toNat_bit0 (c : Bool) : (bit0 64 c).toNat = if c then 1 else 0 := by
  cases c <;> rfl

theorem toNat_and63 (x : Nat) (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x &&& BitVec.ofNat 64 63).toNat = x % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem getLsbD_one_shl (s t : Nat) (hs : s < 64) (ht : t < 64) :
    (BitVec.ofNat 64 1 <<< s).getLsbD t = decide (t = s) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [ht, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, testBit_one']
  by_cases h : t = s
  · subst h; simp
  · by_cases h' : t < s
    · simp [h', h]
    · simp [h', h, show t - s ≠ 0 by omega]

/-- Row-major index into the match table. -/
theorem idx_inj {nb c c' k k' : Nat} (hk : k < nb) (hk' : k' < nb) (h : c * nb + k = c' * nb + k') :
    c = c' ∧ k = k' := by
  have h1 : (c * nb + k) / nb = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (c' * nb + k') / nb = c' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk', Nat.zero_add]
  have hc : c = c' := by rw [← h1, ← h2, h]
  subst hc; exact ⟨rfl, by omega⟩

theorem idx_lt {nb c k : Nat} (hc : c < 256) (hk : k < nb) : c * nb + k < 256 * nb := by
  have : c * nb + nb ≤ 256 * nb := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  omega

/-! ## The block statement -/

macro "lk" : tactic => `(tactic| simp only [State.setLocal_locals, State.setLocal_arrs, State.setArr_arrs,
    State.setArr_locals, String.reduceEq, ite_true, ite_false, eval_bin, eval_var, eval_lit, eval_un, eval_load_eq,
    evalBin, binBV, BinOp.isCmp, arithBV, evalUn, Bool.false_eq_true, Option.bind_some, Option.map_some,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, Option.bind_eq_bind, *])
/-- Executing `blockStmt` on block `kv` computes `blockStep` on the block's words. -/
theorem blockStmt_exec (st : State) (x : String) (kv : Nat) (hkv : kv < 2^64)
    (hx : x ∉ ["pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"])
    (PV MV PEQ : Buf) (pvk mvk eqv base : BitVec 64) (hp hn : Bool)
    (hk : st.locals x = some (.u64 (BitVec.ofNat 64 kv)))
    (hpv : st.arrs "pv" = some PV) (hmv : st.arrs "mv" = some MV) (hpeq : st.arrs "peq" = some PEQ)
    (hbase : st.locals "base" = some (.u64 base))
    (hhp : st.locals "hp" = some (.u64 (bit0 64 hp))) (hhn : st.locals "hn" = some (.u64 (bit0 64 hn)))
    (hPVs : kv < PV.size) (hMVs : kv < MV.size) (hPVe : PV.elt = .u64) (hMVe : MV.elt = .u64)
    (hPVd : PV.data kv = some (.u64 pvk)) (hMVd : MV.data kv = some (.u64 mvk))
    (hPEQs : (base + BitVec.ofNat 64 kv).toNat < PEQ.size) (hPEQd : PEQ.data (base + BitVec.ofNat 64 kv).toNat = some (.u64 eqv)) :
    ∃ st', exec (blockStmt (.var x)) st = some st' ∧
      st'.arrs "pv" = some (PV.write kv (.u64 (blockStep pvk mvk eqv hp hn).pv)) ∧
      st'.arrs "mv" = some (MV.write kv (.u64 (blockStep pvk mvk eqv hp hn).mv)) ∧
      st'.locals "ph" = some (.u64 (blockStep pvk mvk eqv hp hn).ph) ∧
      st'.locals "mh" = some (.u64 (blockStep pvk mvk eqv hp hn).mh) ∧
      (∀ y, y ∉ ["pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"] → st'.locals y = st.locals y) ∧
      (∀ y, y ≠ "pv" → y ≠ "mv" → st'.arrs y = st.arrs y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  have e1 : kv % 18446744073709551616 = kv := Nat.mod_eq_of_lt hkv
  -- name the intermediate values
  obtain ⟨xv, hxv⟩ : ∃ z, eqv ||| mvk = z := ⟨_, rfl⟩
  obtain ⟨eq', heq'⟩ : ∃ z, eqv ||| bit0 64 hn = z := ⟨_, rfl⟩
  obtain ⟨xh, hxh⟩ : ∃ z, (((eq' &&& pvk) + pvk) ^^^ pvk) ||| eq' = z := ⟨_, rfl⟩
  obtain ⟨ph, hph⟩ : ∃ z, mvk ||| ~~~(xh ||| pvk) = z := ⟨_, rfl⟩
  obtain ⟨mh, hmh⟩ : ∃ z, pvk &&& xh = z := ⟨_, rfl⟩
  obtain ⟨php, hphp⟩ : ∃ z, (ph <<< 1) ||| bit0 64 hp = z := ⟨_, rfl⟩
  obtain ⟨mhp, hmhp⟩ : ∃ z, (mh <<< 1) ||| bit0 64 hn = z := ⟨_, rfl⟩
  have epv : (blockStep pvk mvk eqv hp hn).pv = mhp ||| ~~~(xv ||| php) := by
    subst_vars; rfl
  have emv : (blockStep pvk mvk eqv hp hn).mv = php &&& xv := by subst_vars; rfl
  have eph : (blockStep pvk mvk eqv hp hn).ph = ph := by subst_vars; rfl
  have emh : (blockStep pvk mvk eqv hp hn).mh = mh := by subst_vars; rfl
  rw [epv, emv, eph, emh]
  clear epv emv eph emh
  simp only [blockStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.v_def, DSL.ld_def, DSL.st_def,
    DSL.add_def, DSL.or_def, DSL.and_def, DSL.xor_def, DSL.compl_def, DSL.shl_def, DSL.ofNat_def]
  rw [exec_seq_of (exec_assign_of (v := .u64 pvk) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 mvk) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 eqv) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 xv) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 eq') (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 xh) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 ph) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 mh) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 php) (by lk)),
    exec_seq_of (exec_assign_of (v := .u64 mhp) (by lk))]
  have ek : (BitVec.ofNat 64 kv).toNat = kv := by simp [e1]
  rw [exec_seq_of (exec_store_of (buf := PV) (iv := BitVec.ofNat 64 kv) (v := .u64 (mhp ||| ~~~(xv ||| php)))
      (by lk) (by lk) (by lk) (by rw [ek]; exact hPVs) (by simp [Val.ty, hPVe])),
    exec_store_of (buf := MV) (iv := BitVec.ofNat 64 kv) (v := .u64 (php &&& xv))
      (by lk) (by lk) (by lk) (by rw [ek]; exact hMVs) (by simp [Val.ty, hMVe])]
  rw [ek]
  refine ⟨_, rfl, by lk, by lk, by lk, by lk, ?_, ?_⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hy
    simp only [State.setLocal_locals, State.setArr_locals, g1, g2, g3, g4, g5, g6, g7, g8, g9, ite_false]
  · intro y hy1 hy2
    simp only [State.setLocal_arrs, State.setArr_arrs, hy1, hy2, ite_false]

end LeanHPC.Kernels.Myers
