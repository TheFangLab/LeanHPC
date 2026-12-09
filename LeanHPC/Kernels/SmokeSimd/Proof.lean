/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the SIMD smoke kernels
-/
import LeanHPC.Kernels.SmokeSimd.Kernel
import LeanHPC.IR.Logic
import LeanHPC.IR.VecLemmas
import LeanHPC.Compiler.FuncCorrect

namespace LeanHPC.Kernels.SmokeSimd

open IR Vec

/-- A byte string as a `uint8_t` buffer. -/
def bytes (a : List (BitVec 8)) : Buf := Buf.ofList .u8 (a.map .u8)

/-- A list of 32-bit words as a `uint32_t` buffer. -/
def words (a : List (BitVec 32)) : Buf := Buf.ofList .u32 (a.map .u32)

/-- Arguments of `lhpc_lcp_simd(a, b, n)`. -/
def lcpArgs (a b : List (BitVec 8)) (n : Nat) : List Arg :=
  [.array (bytes a), .array (bytes b), .scalar (.u64 (BitVec.ofNat 64 n))]

/-- Arguments of `lhpc_wfa_step(om, oi, od, out, sc, pen)`. -/
def wfaArgs (om oi od : List (BitVec 32)) (O : Buf) (S : List (BitVec 8)) (pen : BitVec 8) : List Arg :=
  [.array (words om), .array (words oi), .array (words od), .array O, .array (bytes S), .scalar (.u8 pen)]

set_option linter.unusedSimpArgs false

/-! ## Vector loads of list buffers -/

theorem vread_bytes (a : List (BitVec 8)) (i : Nat) (h : i + 32 ≤ a.length) :
    (bytes a).vread i = some (pack 8 (fun j => (a.getD (i + j) 0).toNat)) := by
  rw [bytes, vread_ofList _ _ _ (by simpa [IntTy.width] using h)]
  congr 2
  funext j
  simp only [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases a[i + j]? <;> rfl

theorem vread_words (a : List (BitVec 32)) (i : Nat) (h : i + 8 ≤ a.length) :
    (words a).vread i = some (pack 32 (fun j => (a.getD (i + j) 0).toNat)) := by
  rw [words, vread_ofList _ _ _ (by simpa [IntTy.width] using h)]
  congr 2
  funext j
  simp only [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases a[i + j]? <;> rfl

/-! ## The wavefront step -/

/-- Next offset on lane `j`: `max(om[j] + 1, oi[j], od[j])`, signed, with wrapping `+1`. -/
def nextOff (om oi od : List (BitVec 32)) (j : Nat) : BitVec 32 :=
  maxS (maxS (om.getD j 0 + 1) (oi.getD j 0)) (od.getD j 0)

/-- Saturating score update. -/
def satAdd (x pen : BitVec 8) : BitVec 8 := BitVec.ofNat 8 (min (x.toNat + pen.toNat) 255)

/-- Maximum new score. -/
def satMax (S : List (BitVec 8)) (pen : BitVec 8) : Nat := foldMax (fun j => (satAdd (S.getD j 0) pen).toNat) 32

theorem nextOff_toInt (om oi od : List (BitVec 32)) (j : Nat) :
    (nextOff om oi od j).toInt = max (max (om.getD j 0 + 1).toInt (oi.getD j 0).toInt) (od.getD j 0).toInt := by
  simp [nextOff, maxS_toInt]

theorem satMax_spec (S : List (BitVec 8)) (pen : BitVec 8) :
    (∀ j < 32, (satAdd (S.getD j 0) pen).toNat ≤ satMax S pen) ∧
    ∃ j < 32, satMax S pen = (satAdd (S.getD j 0) pen).toNat := by
  refine ⟨fun j hj => le_foldMax (fun j => (satAdd (S.getD j 0) pen).toNat) 32 j hj, ?_⟩
  have key : ∀ n, 0 < n → ∃ j < n, foldMax (fun j => (satAdd (S.getD j 0) pen).toNat) n =
      (satAdd (S.getD j 0) pen).toNat := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [foldMax]
      by_cases h0 : n = 0
      · subst h0; exact ⟨0, by omega, by simp [foldMax]⟩
      · obtain ⟨j, hj, hjv⟩ := ih (by omega)
        by_cases hle : foldMax (fun j => (satAdd (S.getD j 0) pen).toNat) n ≤ (satAdd (S.getD n 0) pen).toNat
        · exact ⟨n, by omega, by omega⟩
        · exact ⟨j, by omega, by omega⟩
  exact key 32 (by omega)

/-- The vectors computed by the step. -/
def wfaO (om oi od : List (BitVec 32)) : V256 :=
  VBinOp.eval .max_i32 (VBinOp.eval .max_i32
    (VBinOp.eval .add_i32 (pack 32 (fun j => (om.getD (0 + j) 0).toNat)) (VSplatOp.eval .u32 1))
    (pack 32 (fun j => (oi.getD (0 + j) 0).toNat))) (pack 32 (fun j => (od.getD (0 + j) 0).toNat))

def wfaS (S : List (BitVec 8)) (pen : BitVec 8) : V256 :=
  VBinOp.eval .adds_u8 (pack 8 (fun j => (S.getD (0 + j) 0).toNat)) (VSplatOp.eval .u8 pen.toNat)

theorem lane_wfaO (om oi od : List (BitVec 32)) (j : Nat) (hj : j < 8) :
    lane 32 (wfaO om oi od) j = nextOff om oi od j := by
  simp only [wfaO, VBinOp.eval]
  rw [lane_map2 laneW32 _ _ _ (by omega), lane_map2 laneW32 _ _ _ (by omega),
    lane_map2 laneW32 _ _ _ (by omega), lane_pack laneW32 _ (by omega), lane_pack laneW32 _ (by omega),
    lane_pack laneW32 _ (by omega), lane_splat_u32 1 hj]
  simp [nextOff, VSplatOp.width]

theorem lane_wfaS (S : List (BitVec 8)) (pen : BitVec 8) (j : Nat) (hj : j < 32) :
    lane 8 (wfaS S pen) j = satAdd (S.getD j 0) pen := by
  simp only [wfaS, VBinOp.eval]
  rw [lane_map2 laneW8 _ _ _ (by omega), lane_pack laneW8 _ (by omega), lane_splat_u8 _ hj]
  simp [addsU, satAdd, VSplatOp.width]

theorem hmax_wfaS (S : List (BitVec 8)) (pen : BitVec 8) :
    VReduceOp.eval .hmax_u8 (wfaS S pen) = BitVec.ofNat 32 (satMax S pen) := by
  simp only [VReduceOp.eval, satMax]
  rw [foldMax_congr (fun j => (lane 8 (wfaS S pen) j).toNat) (fun j => (satAdd (S.getD j 0) pen).toNat) 32
    (fun j hj => by rw [lane_wfaS S pen j hj])]

/-- **Kernel correctness (IR level).** -/
theorem wfa_run (om oi od : List (BitVec 32)) (O : Buf) (S : List (BitVec 8)) (pen : BitVec 8)
    (hm : 8 ≤ om.length) (hi : 8 ≤ oi.length) (hd : 8 ≤ od.length) (hO : O.elt = .u32) (hOs : 8 ≤ O.size)
    (hS : 32 ≤ S.length) :
    ∃ st' O' S', wfaNextOrSatStep.run (wfaArgs om oi od O S pen) =
        some (.u32 (BitVec.ofNat 32 (satMax S pen)), st') ∧
      st'.arrs "out" = some O' ∧ O'.elt = .u32 ∧ O'.size = O.size ∧
      (∀ j < 8, O'.data j = some (.u32 (nextOff om oi od j))) ∧ (∀ j, 8 ≤ j → O'.data j = O.data j) ∧
      st'.arrs "sc" = some S' ∧ S'.elt = .u8 ∧ S'.size = S.length ∧
      (∀ j < 32, S'.data j = some (.u8 (satAdd (S.getD j 0) pen))) ∧
      (∀ j, 32 ≤ j → S'.data j = (bytes S).data j) := by
  obtain ⟨S0, hS0, hm0, hi0, hd0, hO0, hs0, hp0⟩ : ∃ S0, initState wfaNextOrSatStep.params
      (wfaArgs om oi od O S pen) = some S0 ∧ S0.arrs "om" = some (words om) ∧
      S0.arrs "oi" = some (words oi) ∧ S0.arrs "od" = some (words od) ∧ S0.arrs "out" = some O ∧
      S0.arrs "sc" = some (bytes S) ∧ S0.locals "pen" = some (.u8 pen) := by
    simp [initState, wfaNextOrSatStep, DSL.fnv, DSL.arr, DSL.arrMut, DSL.scalar, wfaArgs, argOK, bytes,
      words, Buf.ofList, hO, Val.ty, List.lookup]
  let S1 := S0.setLocal "o" (.v256 (wfaO om oi od))
  let S2 := S1.setArr "out" (O.vwrite 0 (wfaO om oi od))
  let S3 := S2.setLocal "s" (.v256 (wfaS S pen))
  let S4 := S3.setArr "sc" ((bytes S).vwrite 0 (wfaS S pen))
  have hvO : veval S0 (DSL.vbin .max_i32 (DSL.vbin .max_i32 (DSL.vbin .add_i32 (DSL.vld "om" 0)
      (DSL.vsplat .u32 (DSL.u32 1))) (DSL.vld "oi" 0)) (DSL.vld "od" 0)) = some (wfaO om oi od) := by
    simp [veval, DSL.vbin, DSL.vld, DSL.vsplat, eval, hm0, hi0, hd0, vread_words om 0 (by omega),
      vread_words oi 0 (by omega), vread_words od 0 (by omega), splatTy, Val.ty, wfaO]
  have hvS : veval S2 (DSL.vbin .adds_u8 (DSL.vld "sc" 0) (DSL.vsplat .u8 (DSL.v "pen"))) =
      some (wfaS S pen) := by
    simp [veval, DSL.vbin, DSL.vld, DSL.vsplat, eval, S2, S1, hs0, hp0, vread_bytes S 0 (by omega),
      splatTy, Val.ty, wfaS]
  have h1 : exec (DSL.vset "o" (DSL.vbin .max_i32 (DSL.vbin .max_i32 (DSL.vbin .add_i32 (DSL.vld "om" 0)
      (DSL.vsplat .u32 (DSL.u32 1))) (DSL.vld "oi" 0)) (DSL.vld "od" 0))) S0 = some S1 :=
    exec_vassign_iff.mpr ⟨_, hvO, rfl⟩
  have h2 : exec (DSL.vst "out" 0 (DSL.vv "o")) S1 = some S2 :=
    exec_vstore_iff.mpr ⟨O, BitVec.ofNat 64 0, wfaO om oi od, by simp [S1, hO0], rfl,
      by simp [veval, DSL.vv, S1], by simp [Buf.vlen, hO, IntTy.width]; omega, by simp [S2]⟩
  have h3 : exec (DSL.vset "s" (DSL.vbin .adds_u8 (DSL.vld "sc" 0) (DSL.vsplat .u8 (DSL.v "pen")))) S2 =
      some S3 := exec_vassign_iff.mpr ⟨_, hvS, rfl⟩
  have h4 : exec (DSL.vst "sc" 0 (DSL.vv "s")) S3 = some S4 :=
    exec_vstore_iff.mpr ⟨bytes S, BitVec.ofNat 64 0, wfaS S pen, by simp [S3, S2, S1, hs0], rfl,
      by simp [veval, DSL.vv, S3], by simp [Buf.vlen, bytes, Buf.ofList, IntTy.width]; omega, by simp [S4]⟩
  have hx : exec wfaNextOrSatStep.body S0 = some S4 := by
    simp only [wfaNextOrSatStep, DSL.fnv, wfaBody, DSL.block, Stmt.block_cons₂, Stmt.block_one, exec_seq, h1,
      Option.bind_some, h2, h3, h4]
  refine ⟨S4, O.vwrite 0 (wfaO om oi od), (bytes S).vwrite 0 (wfaS S pen), ?_, by simp [S4, S3, S2],
    by simp [hO], by simp, ?_, ?_, by simp [S4], by simp [bytes, Buf.ofList], by simp [bytes, Buf.ofList],
    ?_, ?_⟩
  · simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, hx]
    simp [wfaNextOrSatStep, DSL.fnv, DSL.vred, eval, S4, S3, hmax_wfaS]
  · intro j hj
    rw [vwrite_data_of _ .u32 hO]
    simp [IntTy.width, hj, Val.ofNat, lane_wfaO om oi od j hj]
  · intro j hj
    rw [vwrite_data_of _ .u32 hO]
    simp [IntTy.width, show ¬ j < 8 by omega]
  · intro j hj
    simp [vwrite_data, Buf.vlen, bytes, Buf.ofList, IntTy.width, hj, Val.ofNat, lane_wfaS S pen j hj]
  · intro j hj
    simp [vwrite_data, Buf.vlen, bytes, Buf.ofList, IntTy.width, show ¬ j < 32 by omega]

theorem bytes_WT (s : List (BitVec 8)) : (Arg.array (bytes s)).WT := by
  intro i v _ hv
  simp only [bytes, Buf.ofList, List.getElem?_map] at hv
  rcases hs : s[i]? with _ | x <;> simp [hs] at hv
  subst hv; simp [Val.ty, bytes, Buf.ofList]

theorem words_WT (s : List (BitVec 32)) : (Arg.array (words s)).WT := by
  intro i v _ hv
  simp only [words, Buf.ofList, List.getElem?_map] at hv
  rcases hs : s[i]? with _ | x <;> simp [hs] at hv
  subst hv; simp [Val.ty, words, Buf.ofList]

theorem wfaArgs_WT (om oi od : List (BitVec 32)) (O : Buf) (S : List (BitVec 8)) (pen : BitVec 8)
    (hO : (Arg.array O).WT) : ∀ x ∈ wfaArgs om oi od O S pen, x.WT := by
  intro x hx
  simp only [wfaArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact words_WT om
  · exact words_WT oi
  · exact words_WT od
  · exact hO
  · exact bytes_WT S
  · trivial

theorem satMax_le (S : List (BitVec 8)) (pen : BitVec 8) : satMax S pen ≤ 255 :=
  foldMax_le _ 255 32 (fun j _ => by
    have := (satAdd (S.getD j 0) pen).isLt
    simp [satAdd] at this ⊢
    omega)

/-- **Kernel correctness (C level).**  The C function `lhpc_wfa_step` produced by
the verified compiler runs without undefined behaviour, returns the maximum new
score, and leaves the next offsets in `out[0..8)` and the saturated scores in
`sc[0..32)`. -/
theorem wfa_C (cf : C.CFunc) (hc : Compiler.compileFunc wfaNextOrSatStep = some cf)
    (om oi od : List (BitVec 32)) (O : Buf) (S : List (BitVec 8)) (pen : BitVec 8)
    (hm : 8 ≤ om.length) (hi : 8 ≤ oi.length) (hd : 8 ≤ od.length) (hO : O.elt = .u32) (hOs : 8 ≤ O.size)
    (hS : 32 ≤ S.length) (hOwt : (Arg.array O).WT) :
    ∃ mem', cf.Run (Compiler.argsC (wfaArgs om oi od O S pen)) (Compiler.memC (wfaArgs om oi od O S pen))
        (.uint, (satMax S pen : Int)) mem' ∧
      (∃ cb, mem' 3 = some cb ∧ ∀ j < 8, cb.data j = some ((nextOff om oi od j).toNat : Int)) ∧
      (∃ cb, mem' 4 = some cb ∧ ∀ j < 32, cb.data j = some ((satAdd (S.getD j 0) pen).toNat : Int)) := by
  obtain ⟨st', O', S', hrun, hO', _, hO's, hOd, _, hS', _, hS's, hSd, _⟩ :=
    wfa_run om oi od O S pen hm hi hd hO hOs hS
  obtain ⟨mem', hRun, harr⟩ :=
    Compiler.compileFunc_correct wfaNextOrSatStep cf hc _ (wfaArgs_WT om oi od O S pen hOwt) _ _ hrun
  obtain ⟨cbO, hcbO, hcbOs, hcbOd⟩ := harr "out" .u32 true O' rfl hO'
  obtain ⟨cbS, hcbS, hcbSs, hcbSd⟩ := harr "sc" .u8 true S' rfl hS'
  have hlt : satMax S pen < 2 ^ 32 := by have := satMax_le S pen; omega
  refine ⟨mem', ?_, ⟨cbO, hcbO, fun j hj => ?_⟩, ⟨cbS, hcbS, fun j hj => ?_⟩⟩
  · simpa [Val.toNat, Compiler.tyC, Compiler.cty, wfaNextOrSatStep, DSL.fnv, Nat.mod_eq_of_lt hlt] using hRun
  · rw [hcbOd j (by omega), hOd j hj]; rfl
  · rw [hcbSd j (by omega), hSd j hj]; rfl

/-! ## Longest common prefix -/

/-- `r` is the length of the longest common prefix of `a[0..n)` and `b[0..n)`. -/
def IsLcp (a b : List (BitVec 8)) (n r : Nat) : Prop :=
  r ≤ n ∧ (∀ i < r, a.getD i 0 = b.getD i 0) ∧ (r < n → a.getD r 0 ≠ b.getD r 0)

theorem IsLcp.unique {a b : List (BitVec 8)} {n r r' : Nat} (h : IsLcp a b n r) (h' : IsLcp a b n r') :
    r = r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  by_cases hlt : r < r'
  · exact absurd (h2' r hlt) (h3 (by omega))
  · by_cases hlt' : r' < r
    · exact absurd (h2 r' hlt') (h3' (by omega))
    · omega

/-- The least `j` with `P j`, given some witness. -/
theorem exists_least {P : Nat → Prop} [DecidablePred P] :
    ∀ n, (∃ l ≤ n, P l) → ∃ j, P j ∧ ∀ l < j, ¬ P l := by
  intro n
  induction n with
  | zero =>
    rintro ⟨l, hl, hp⟩
    exact ⟨l, hp, fun l' hl' => absurd hl' (by omega)⟩
  | succ n ih =>
    rintro ⟨l, hl, hp⟩
    by_cases h : ∃ l ≤ n, P l
    · exact ih h
    · have hl' : l = n + 1 := by
        by_cases h' : l ≤ n
        · exact absurd ⟨l, h', hp⟩ h
        · omega
      subst hl'
      exact ⟨n + 1, hp, fun l' hl' hp' => h ⟨l', by omega, hp'⟩⟩

/-- All-ones `u32` mask. -/
abbrev ones : BitVec 32 := BitVec.ofNat 32 4294967295

section Lcp
variable (a b : List (BitVec 8)) (n : Nat)

/-- Block `q` (bytes `32 q … 32 q + 31`) is equal in `a` and `b`. -/
def good (q : Nat) : Prop := ∀ j < 32, a.getD (32 * q + j) 0 = b.getD (32 * q + j) 0

/-- `movemask(cmpeq)` of block `q`. -/
def blockMask (q : Nat) : BitVec 32 :=
  eqMask (fun j => (a.getD (32 * q + j) 0).toNat) (fun j => (b.getD (32 * q + j) 0).toNat)

theorem byte_eq_iff (x y : BitVec 8) : x.toNat % 256 = y.toNat % 256 ↔ x = y := by
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
  exact ⟨BitVec.eq_of_toNat_eq, fun h => h ▸ rfl⟩

theorem blockMask_ones (q : Nat) : blockMask a b q = ones ↔ good a b q := by
  unfold blockMask good
  rw [eqMask_eq_ones]
  simp only [byte_eq_iff]

/-- Unchanged parts of the state. -/
def LFrame (st : State) : Prop :=
  st.arrs "a" = some (bytes a) ∧ st.arrs "b" = some (bytes b) ∧
  st.locals "n" = some (.u64 (BitVec.ofNat 64 n)) ∧ st.locals "nb" = some (.u64 (BitVec.ofNat 64 (n / 32)))

theorem LFrame.set {a b : List (BitVec 8)} {n : Nat} {st : State} (h : LFrame a b n st) (x : String) (v : Val)
    (hx1 : x ≠ "n") (hx2 : x ≠ "nb") : LFrame a b n (st.setLocal x v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simp [Ne.symm hx1, h3], by simp [Ne.symm hx2, h4]⟩

/-- Invariant of the block loop (before block `kk`). -/
def BInv (kk : Nat) (st : State) : Prop :=
  LFrame a b n st ∧ ∃ M, st.locals "m" = some (.u32 M) ∧ (∀ q, q + 1 < kk → good a b q) ∧
    (kk = 0 → M = ones) ∧ (0 < kk → M = blockMask a b (kk - 1))

/-- State after the block loop. -/
def BExit (st : State) : Prop :=
  LFrame a b n st ∧ ∃ kk M, st.locals "k" = some (.u64 (BitVec.ofNat 64 kk)) ∧
    st.locals "m" = some (.u32 M) ∧ kk ≤ n / 32 ∧ (∀ q, q + 1 < kk → good a b q) ∧
    ((M = ones ∧ kk = n / 32 ∧ ∀ q < n / 32, good a b q) ∨ (0 < kk ∧ M = blockMask a b (kk - 1) ∧ M ≠ ones))

end Lcp

theorem shl5 (q : Nat) (_h : 32 * q < 2 ^ 64) :
    BitVec.ofNat 64 q <<< 5 = BitVec.ofNat 64 (32 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem ofNat64_sub (x y : Nat) (hy : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x - y < 2 ^ 64 by omega)]
  omega

theorem block_step (a b : List (BitVec 8)) (n : Nat) (hn : n < 2 ^ 64) (ha : n ≤ a.length) (hb : n ≤ b.length)
    (kk : Nat) (st : State) (hk : kk < n / 32) (hI : BInv a b n kk st) :
    (eval (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk))) (DSL.v "m" =ᵤ ones32) = some (.bool false) ∧
      BExit a b n (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk)))) ∨
    (eval (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk))) (DSL.v "m" =ᵤ ones32) = some (.bool true) ∧
      ∃ st', exec lcpBlock (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk))) = some st' ∧ BInv a b n (kk + 1) st') := by
  obtain ⟨hF, M, hM, hgood, h0, h1⟩ := hI
  have hcond : eval (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk))) (DSL.v "m" =ᵤ ones32) =
      some (.bool (M == ones)) := by
    simp [eval, hM, ones32, evalBin, binBV, BinOp.isCmp, cmpBV]
  by_cases hMo : M = ones
  · right
    refine ⟨by rw [hcond, hMo]; simp, ?_⟩
    have h32 : 32 * kk + 32 ≤ n := by omega
    let E := VBinOp.eval .cmpeq_u8 (pack 8 (fun j => (a.getD (32 * kk + j) 0).toNat))
      (pack 8 (fun j => (b.getD (32 * kk + j) 0).toNat))
    let st1 := (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk))).setLocal "e" (.v256 E)
    have hidx : eval (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk))) (DSL.v "k" <<< (5 : Expr)) =
        some (.u64 (BitVec.ofNat 64 (32 * kk))) := by
      simp [eval, evalBin, binBV, BinOp.isCmp, arithBV, shl5 kk (by omega)]
    have hE : veval (st.setLocal "k" (.u64 (BitVec.ofNat 64 kk)))
        (DSL.vbin .cmpeq_u8 (DSL.vld "a" (DSL.v "k" <<< (5 : Expr))) (DSL.vld "b" (DSL.v "k" <<< (5 : Expr)))) =
        some E := by
      simp only [veval, DSL.vbin, DSL.vld, hidx]
      simp [hF.1, hF.2.1, vread_bytes a (32 * kk) (by omega), vread_bytes b (32 * kk) (by omega),
        Nat.mod_eq_of_lt (show 32 * kk < 2 ^ 64 by omega), E]
    refine ⟨st1.setLocal "m" (.u32 (blockMask a b kk)), ?_, ?_⟩
    · simp only [lcpBlock, DSL.block, Stmt.block_cons₂, Stmt.block_one, exec_seq, DSL.vset]
      rw [exec_vassign_iff.mpr ⟨E, hE, rfl⟩, Option.bind_some]
      simp [exec, eval, DSL.vred, st1, E, blockMask, movemask_cmpeq]
    · refine ⟨((hF.set "k" _ (by decide) (by decide)).set "e" _ (by decide) (by decide)).set "m" _
        (by decide) (by decide), blockMask a b kk, by simp, fun q hq => ?_, fun h => by omega, fun _ => by simp⟩
      by_cases hq' : q + 1 < kk
      · exact hgood q hq'
      · have hq'' : q = kk - 1 := by omega
        have hkk : 0 < kk := by omega
        subst hq''
        exact (blockMask_ones a b (kk - 1)).1 ((h1 hkk).symm.trans hMo)
  · left
    refine ⟨by rw [hcond]; simp [hMo], hF.set "k" _ (by decide) (by decide), kk, M, by simp,
      by simpa using hM, by omega, hgood, Or.inr ⟨?_, ?_, hMo⟩⟩
    · by_cases hk0 : kk = 0
      · exact absurd (h0 hk0) hMo
      · omega
    · apply h1
      by_cases hk0 : kk = 0
      · exact absurd (h0 hk0) hMo
      · omega

theorem shr5 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 5 = BitVec.ofNat 64 (n / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hn]
  omega

theorem bytes_data (a : List (BitVec 8)) (i : Nat) (h : i < a.length) :
    (bytes a).data i = some (.u8 (a.getD i 0)) := by
  simp [bytes, Buf.ofList, List.getD_eq_getElem?_getD, h]

@[simp] theorem bytes_size (a : List (BitVec 8)) : (bytes a).size = a.length := by simp [bytes, Buf.ofList]

section Tail
variable (a b : List (BitVec 8)) (n B : Nat)

/-- Invariant of the tail loop (bytes `B … B + jj - 1` are equal). -/
def TInv (jj : Nat) (st : State) : Prop :=
  LFrame a b n st ∧ st.locals "base" = some (.u64 (BitVec.ofNat 64 B)) ∧
    ∀ i < jj, a.getD (B + i) 0 = b.getD (B + i) 0

/-- State after the tail loop. -/
def TExit (st : State) : Prop :=
  LFrame a b n st ∧ st.locals "base" = some (.u64 (BitVec.ofNat 64 B)) ∧
    ∃ jj, st.locals "j" = some (.u64 (BitVec.ofNat 64 jj)) ∧ B + jj ≤ n ∧
      (∀ i < jj, a.getD (B + i) 0 = b.getD (B + i) 0) ∧ (B + jj < n → a.getD (B + jj) 0 ≠ b.getD (B + jj) 0)

end Tail

theorem tail_step (a b : List (BitVec 8)) (n B : Nat) (hn : n < 2 ^ 64) (ha : n ≤ a.length)
    (hb : n ≤ b.length) (hB : B ≤ n) (k : Nat) (st : State) (hk : k < n - B) (hI : TInv a b n B k st) :
    (eval (st.setLocal "j" (.u64 (BitVec.ofNat 64 k)))
        (DSL.ld "a" (DSL.v "base" + DSL.v "j") =ᵤ DSL.ld "b" (DSL.v "base" + DSL.v "j")) = some (.bool false) ∧
      TExit a b n B (st.setLocal "j" (.u64 (BitVec.ofNat 64 k)))) ∨
    (eval (st.setLocal "j" (.u64 (BitVec.ofNat 64 k)))
        (DSL.ld "a" (DSL.v "base" + DSL.v "j") =ᵤ DSL.ld "b" (DSL.v "base" + DSL.v "j")) = some (.bool true) ∧
      ∃ st', exec .skip (st.setLocal "j" (.u64 (BitVec.ofNat 64 k))) = some st' ∧ TInv a b n B (k + 1) st') := by
  obtain ⟨hF, hbase, heq⟩ := hI
  have hc : eval (st.setLocal "j" (.u64 (BitVec.ofNat 64 k)))
      (DSL.ld "a" (DSL.v "base" + DSL.v "j") =ᵤ DSL.ld "b" (DSL.v "base" + DSL.v "j")) =
      some (.bool (a.getD (B + k) 0 == b.getD (B + k) 0)) := by
    simp [eval, DSL.ld, DSL.v, DSL.eq, hF.1, hF.2.1, hbase, ofNat64_add,
      Nat.mod_eq_of_lt (show B + k < 2 ^ 64 by omega), show B + k < a.length by omega,
      show B + k < b.length by omega, bytes_data, evalBin, binBV, BinOp.isCmp, cmpBV, arithBV]
  by_cases he : a.getD (B + k) 0 = b.getD (B + k) 0
  · right
    refine ⟨by rw [hc]; simpa using he, _, rfl, hF.set "j" _ (by decide) (by decide), by simpa using hbase,
      fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik; exact he
    · exact heq i (by omega)
  · left
    exact ⟨by rw [hc]; simpa using he, hF.set "j" _ (by decide) (by decide), by simpa using hbase, k, by simp,
      by omega, heq, fun _ => he⟩

theorem block_done (a b : List (BitVec 8)) (n : Nat) (st : State) (hI : BInv a b n (n / 32) st) :
    BExit a b n (st.setLocal "k" (.u64 (BitVec.ofNat 64 (n / 32)))) := by
  obtain ⟨hF, M, hM, hgood, h0, h1⟩ := hI
  refine ⟨hF.set "k" _ (by decide) (by decide), n / 32, M, by simp, by simpa using hM, Nat.le_refl _, hgood, ?_⟩
  by_cases hMo : M = ones
  · refine Or.inl ⟨hMo, rfl, fun q hq => ?_⟩
    by_cases hq' : q + 1 < n / 32
    · exact hgood q hq'
    · have hq'' : q = n / 32 - 1 := by omega
      subst hq''
      exact (blockMask_ones a b _).1 ((h1 (by omega)).symm.trans hMo)
  · have hpos : 0 < n / 32 := by
      by_cases h : n / 32 = 0
      · exact absurd (h0 h) hMo
      · omega
    exact Or.inr ⟨hpos, h1 hpos, hMo⟩

/-- Bytes below `32 * kk` are equal when the blocks below `kk` are. -/
theorem eq_below (a b : List (BitVec 8)) (kk : Nat) (hg : ∀ q < kk, good a b q) (i : Nat) (hi : i < 32 * kk) :
    a.getD i 0 = b.getD i 0 := by
  have := hg (i / 32) (by omega) (i % 32) (by omega)
  rwa [show 32 * (i / 32) + i % 32 = i by omega] at this

/-- **Kernel correctness (IR level).**  `lhpc_lcp_simd(a, b, n)` returns the
length of the longest common prefix of `a[0..n)` and `b[0..n)`. -/
theorem lcp_run (a b : List (BitVec 8)) (n : Nat) (hn : n < 2 ^ 64) (ha : n ≤ a.length) (hb : n ≤ b.length) :
    ∃ r st', lcpSwarOrSimd.run (lcpArgs a b n) = some (.u64 (BitVec.ofNat 64 r), st') ∧ IsLcp a b n r := by
  obtain ⟨S0, hS0, ha0, hb0, hn0⟩ : ∃ S0, initState lcpSwarOrSimd.params (lcpArgs a b n) = some S0 ∧
      S0.arrs "a" = some (bytes a) ∧ S0.arrs "b" = some (bytes b) ∧
      S0.locals "n" = some (.u64 (BitVec.ofNat 64 n)) := by
    simp [initState, lcpSwarOrSimd, DSL.fnv, DSL.arr, DSL.scalar, lcpArgs, argOK, bytes, Buf.ofList, Val.ty,
      List.lookup]
  let S1 := S0.setLocal "nb" (.u64 (BitVec.ofNat 64 (n / 32)))
  let S2 := S1.setLocal "m" (.u32 ones)
  have h1 : exec ("nb" ::= DSL.v "n" >>> (5 : Expr)) S0 = some S1 :=
    exec_assign_of (by simp [eval, DSL.v, hn0, evalBin, binBV, BinOp.isCmp, arithBV, shr5 n hn])
  have h2 : exec ("m" ::= ones32) S1 = some S2 := exec_assign_of rfl
  have hI0 : BInv a b n 0 S2 :=
    ⟨⟨by simp [S2, S1, ha0], by simp [S2, S1, hb0], by simp [S2, S1, hn0], by simp [S2, S1]⟩, ones,
      by simp [S2], fun q hq => by omega, fun _ => rfl, fun h => by omega⟩
  obtain ⟨S3, h3, hX⟩ := exec_forCond (i := "k") (c := DSL.v "m" =ᵤ ones32) (body := lcpBlock)
    (Inv := BInv a b n) (Q := BExit a b n) (hi := DSL.v "nb") (n := n / 32) (by omega)
    (by simp [eval, DSL.v, S2, S1]) (fun k st hk hI => block_step a b n hn ha hb k st hk hI)
    (block_done a b n) hI0
  have h3' : exec (DSL.forWhile "k" 0 (DSL.v "nb") (DSL.v "m" =ᵤ ones32) lcpBlock) S2 = some S3 := h3
  obtain ⟨hF, kk, M, hk3, hM3, hkk, hgood, hcase⟩ := hX
  -- the final `if`
  obtain ⟨r, S4, h4, hr4, hlcp⟩ : ∃ r S4, exec (DSL.if_ (DSL.v "m" ≠ᵤ ones32)
      ("r" ::= ((DSL.v "k" - 1) <<< (5 : Expr)) + DSL.ctz64 (DSL.cast .u64 (~~~(DSL.v "m")))) lcpTail) S3 =
      some S4 ∧ S4.locals "r" = some (.u64 (BitVec.ofNat 64 r)) ∧ IsLcp a b n r := by
    rcases hcase with ⟨hMo, hkn, hall⟩ | ⟨hpos, hMb, hMo⟩
    · -- all full blocks are equal: scalar tail
      subst hMo hkn
      have hc : eval S3 (DSL.v "m" ≠ᵤ ones32) = some (.bool false) := by
        simp [eval, DSL.v, DSL.ne, hM3, ones32, evalBin, binBV, BinOp.isCmp, cmpBV]
      let B := 32 * (n / 32)
      let S5 := S3.setLocal "base" (.u64 (BitVec.ofNat 64 B))
      have h5 : exec ("base" ::= DSL.v "nb" <<< (5 : Expr)) S3 = some S5 :=
        exec_assign_of (by simp [eval, DSL.v, hF.2.2.2, evalBin, binBV, BinOp.isCmp, arithBV,
          shl5 (n / 32) (by omega), B])
      have hT0 : TInv a b n B 0 S5 :=
        ⟨hF.set "base" _ (by decide) (by decide), by simp [S5], fun i hi => by omega⟩
      obtain ⟨S6, h6, hT⟩ := exec_forCond (i := "j")
        (c := DSL.ld "a" (DSL.v "base" + DSL.v "j") =ᵤ DSL.ld "b" (DSL.v "base" + DSL.v "j")) (body := .skip)
        (Inv := TInv a b n B) (Q := TExit a b n B) (hi := DSL.v "n" - DSL.v "base") (n := n - B) (by omega)
        (by simp [eval, DSL.v, S5, hF.2.2.1, evalBin, binBV, BinOp.isCmp, arithBV,
          ofNat64_sub n B (by omega) hn])
        (fun k st hk hI => tail_step a b n B hn ha hb (by omega) k st hk hI)
        (fun st ⟨hF', hb', heq⟩ => ⟨hF'.set "j" _ (by decide) (by decide), by simpa using hb', n - B, by simp,
          by omega, heq, fun h => by omega⟩) hT0
      obtain ⟨hF6, hb6, jj, hj6, hjn, heq6, hne6⟩ := hT
      refine ⟨B + jj, S6.setLocal "r" (.u64 (BitVec.ofNat 64 (B + jj))), ?_, by simp, ?_⟩
      · rw [DSL.if_, exec_ite_false hc]
        simp only [lcpTail, DSL.block, Stmt.block_cons₂, Stmt.block_one, exec_seq, h5, Option.bind_some]
        rw [show exec (DSL.forWhile "j" 0 (DSL.v "n" - DSL.v "base")
          (DSL.ld "a" (DSL.v "base" + DSL.v "j") =ᵤ DSL.ld "b" (DSL.v "base" + DSL.v "j")) .skip) S5 = some S6
          from h6, Option.bind_some]
        exact exec_assign_of (by simp [eval, DSL.v, hb6, hj6, evalBin, binBV, BinOp.isCmp, arithBV, ofNat64_add])
      · refine ⟨by omega, fun i hi => ?_, fun h => hne6 h⟩
        by_cases hiB : i < B
        · exact eq_below a b (n / 32) hall i hiB
        · have := heq6 (i - B) (by omega)
          rwa [show B + (i - B) = i by omega] at this
    · -- block `kk - 1` differs: locate the first mismatch with `ctz64`
      have hc : eval S3 (DSL.v "m" ≠ᵤ ones32) = some (.bool true) := by
        simp [eval, DSL.v, DSL.ne, hM3, ones32, evalBin, binBV, BinOp.isCmp, cmpBV]
        exact hMo
      have hng : ¬ good a b (kk - 1) := fun h => hMo (hMb.trans ((blockMask_ones a b _).2 h))
      have hex : ∃ j ≤ 31, j < 32 ∧ a.getD (32 * (kk - 1) + j) 0 ≠ b.getD (32 * (kk - 1) + j) 0 :=
        Classical.byContradiction fun h => hng fun j hj => Classical.byContradiction fun h' =>
          h ⟨j, by omega, hj, h'⟩
      obtain ⟨j0, ⟨hj0, hne⟩, hmin⟩ := exists_least (P := fun j => j < 32 ∧
          a.getD (32 * (kk - 1) + j) 0 ≠ b.getD (32 * (kk - 1) + j) 0) 31 hex
      have hmin' : ∀ l < j0, a.getD (32 * (kk - 1) + l) 0 = b.getD (32 * (kk - 1) + l) 0 := by
        intro l hl
        by_cases h : a.getD (32 * (kk - 1) + l) 0 = b.getD (32 * (kk - 1) + l) 0
        · exact h
        · exact absurd ⟨by omega, h⟩ (hmin l hl)
      have hctz : BitOp.eval .ctz64 (BitVec.ofNat 64 (~~~M).toNat) = some (BitVec.ofNat 64 j0) := by
        rw [hMb]
        exact ctz_eqMask _ _ j0 hj0 (fun h => hne ((byte_eq_iff _ _).1 h))
          (fun l hl => (byte_eq_iff _ _).2 (hmin' l hl))
      have hlt : 32 * (kk - 1) + 32 ≤ n := by omega
      have hr : eval S3 (((DSL.v "k" - 1) <<< (5 : Expr)) + DSL.ctz64 (DSL.cast .u64 (~~~(DSL.v "m")))) =
          some (.u64 (BitVec.ofNat 64 (32 * (kk - 1) + j0))) := by
        show eval S3 (.bin .add (.bin .shl (.bin .sub (.var "k") (.lit (.u64 (BitVec.ofNat 64 1))))
          (.lit (.u64 (BitVec.ofNat 64 5)))) (.un (.bitop .ctz64) (.cast .u64 (.un .bnot (.var "m"))))) = _
        simp only [eval, hk3, hM3, Option.bind_eq_bind, Option.bind_some, evalUn, evalCast, Val.toNat, Val.ofNat,
          hctz, Option.map_some]
        simp [evalBin, binBV, BinOp.isCmp, arithBV, ofNat64_sub kk 1 (by omega) (by omega),
          shl5 (kk - 1) (by omega), ofNat64_add]
      refine ⟨32 * (kk - 1) + j0, S3.setLocal "r" (.u64 (BitVec.ofNat 64 (32 * (kk - 1) + j0))), ?_, by simp,
        ⟨by omega, fun i hi => ?_, fun _ => hne⟩⟩
      · rw [DSL.if_, exec_ite_true hc]
        exact exec_assign_of hr
      · by_cases hiB : i < 32 * (kk - 1)
        · exact eq_below a b (kk - 1) (fun q hq => hgood q (by omega)) i hiB
        · have := hmin' (i - 32 * (kk - 1)) (by omega)
          rwa [show 32 * (kk - 1) + (i - 32 * (kk - 1)) = i by omega] at this
  have hx : exec lcpSwarOrSimd.body S0 = some S4 := by
    simp only [lcpSwarOrSimd, DSL.fnv, lcpBody, DSL.block, Stmt.block_cons₂, Stmt.block_one, exec_seq, h1,
      Option.bind_some, h2]
    rw [h3', Option.bind_some]
    exact h4
  refine ⟨r, S4, ?_, hlcp⟩
  simp only [Func.run, hS0, Option.bind_eq_bind, Option.bind_some, hx]
  simp [lcpSwarOrSimd, DSL.fnv, DSL.v, eval, hr4]

theorem lcpArgs_WT (a b : List (BitVec 8)) (n : Nat) : ∀ x ∈ lcpArgs a b n, x.WT := by
  intro x hx
  simp only [lcpArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact bytes_WT a
  · exact bytes_WT b
  · trivial

/-- **Kernel correctness (C level).**  The C function `lhpc_lcp_simd` produced
by the verified compiler runs without undefined behaviour and returns the length
of the longest common prefix of `a[0..n)` and `b[0..n)`. -/
theorem lcp_C (cf : C.CFunc) (hc : Compiler.compileFunc lcpSwarOrSimd = some cf)
    (a b : List (BitVec 8)) (n : Nat) (hn : n < 2 ^ 64) (ha : n ≤ a.length) (hb : n ≤ b.length) :
    ∃ (r : Nat) (mem' : C.CMem), cf.Run (Compiler.argsC (lcpArgs a b n)) (Compiler.memC (lcpArgs a b n)) (.ulong, (r : Int)) mem' ∧
      IsLcp a b n r := by
  obtain ⟨r, st', hrun, hlcp⟩ := lcp_run a b n hn ha hb
  obtain ⟨mem', hRun, _⟩ := Compiler.compileFunc_correct lcpSwarOrSimd cf hc _ (lcpArgs_WT a b n) _ _ hrun
  have hlt : r < 2 ^ 64 := by have := hlcp.1; omega
  refine ⟨r, mem', ?_, hlcp⟩
  simpa [Val.toNat, Compiler.tyC, Compiler.cty, lcpSwarOrSimd, DSL.fnv, Nat.mod_eq_of_lt hlt] using hRun

/-- The verified compiler accepts the kernels (checked by kernel reduction). -/
theorem lcp_compiles : (Compiler.compileFunc lcpSwarOrSimd).isSome = true := by decide

theorem wfa_compiles : (Compiler.compileFunc wfaNextOrSatStep).isSome = true := by decide

end LeanHPC.Kernels.SmokeSimd
