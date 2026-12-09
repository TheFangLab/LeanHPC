/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Correctness of the path kernel: the traceback

`TInv`: at cell `(i, j)` the bytes `ops[p .. m+n)` encode an edit script
`ops` that aligns the suffixes `a[i..)` and `b[j..)` and whose cost plus
`D(i, j)` is the edit distance.  `tb_step`: one traceback step preserves this,
and moves to a cell with smaller `i + j` (or does nothing at `(0, 0)`).
-/
import LeanHPC.Kernels.Myers.PathColumn
import LeanHPC.Algo.Myers.Trace

namespace LeanHPC.Kernels.Myers

open IR Algo.Myers Spec IR.NatEval

local notation "N64" x => Val.u64 (BitVec.ofNat 64 x)

/-- Byte code of an edit operation (extended CIGAR). -/
def opByte : Op → Nat
  | .M => 61
  | .X => 88
  | .D => 68
  | .I => 73

section
variable (a b : List (BitVec 8))

/-- Invariant of the traceback loops; `R` constrains `i + j`. -/
def TInv (nb : Nat) (VH HH : Buf) (R : Nat → Prop) (st : State) : Prop :=
  st.locals "m" = some (N64 a.length) ∧ st.locals "n" = some (N64 b.length) ∧
  st.arrs "a" = some (DP.bytes a) ∧ st.arrs "b" = some (DP.bytes b) ∧
  (0 < a.length → st.locals "nb" = some (N64 nb) ∧ st.arrs "vh" = some VH ∧ st.arrs "hh" = some HH ∧
    HistOK a b nb b.length 0 VH HH ∧ nb = (a.length - 1) / 64 + 1) ∧
  ∃ (i j p : Nat) (ops : List Op) (OPS : Buf), st.locals "i" = some (N64 i) ∧ st.locals "j" = some (N64 j) ∧
    st.locals "p" = some (N64 p) ∧ st.arrs "ops" = some OPS ∧ OPS.elt = .u8 ∧ a.length + b.length ≤ OPS.size ∧
    i ≤ a.length ∧ j ≤ b.length ∧ i + j ≤ p ∧ p ≤ a.length + b.length ∧ R (i + j) ∧
    ops.length = a.length + b.length - p ∧
    (∀ q (hq : q < ops.length), OPS.data (p + q) = some (.u8 (BitVec.ofNat 8 (opByte ops[q])))) ∧
    Aligns ops (a.drop i) (b.drop j) ∧ cost ops + dpMat a b i j = editDist a b

end

/-! ## Evaluation helpers -/

theorem x_bitv {st : State} {e : Expr} {w : BitVec 64} {s : Nat} {x : String} (he : eval st e = some (.u64 w))
    (hs : st.locals x = some (N64 s)) (hs64 : s < 64) :
    eval st (.bin .band (.bin .shr e (.var x)) (.lit (N64 1))) = some (.u64 (bit0 64 (w.getLsbD s))) := by
  simp only [eval_bin, he, eval_var, hs, eval_lit, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV,
    Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), hs64,
    ite_true, Option.map_some]
  rw [shr_and_one]

theorem x_eq1 {st : State} {e : Expr} {c : Bool} (he : eval st e = some (.u64 (bit0 64 c))) :
    eval st (.bin .eq e (.lit (N64 1))) = some (.bool c) := by
  cases c <;> simp [eval_bin, he, eval_lit, evalBin, binBV, BinOp.isCmp, cmpBV, bit0] <;> decide

theorem x_eqb {st : State} {e₁ e₂ : Expr} {x y : BitVec 8} (h₁ : eval st e₁ = some (.u8 x))
    (h₂ : eval st e₂ = some (.u8 y)) : eval st (.bin .eq e₁ e₂) = some (.bool (decide (x = y))) := by
  simp [eval_bin, h₁, h₂, evalBin, binBV, BinOp.isCmp, cmpBV]
  by_cases h : x = y <;> simp [h]

theorem x_and63 {st : State} {e : Expr} {x : Nat} (he : eval st e = some (N64 x)) (hx : x < 2 ^ 64) :
    eval st (.bin .band e (.lit (N64 63))) = some (N64 (x % 64)) := by
  simp only [eval_bin, he, eval_lit, Option.bind_some, evalBin, binBV, BinOp.isCmp, arithBV, Bool.false_eq_true,
    ite_false, Option.map_some]
  congr 2; apply BitVec.eq_of_toNat_eq
  rw [toNat_and63 _ hx]; simp; omega

theorem x_ld_byte {st : State} {arr : String} {e : Expr} {xs : List (BitVec 8)} {p : Nat}
    (hb : st.arrs arr = some (DP.bytes xs)) (hi : eval st e = some (N64 p)) (hp : p < xs.length) (hp64 : p < 2 ^ 64) :
    eval st (.load arr e) = some (.u8 xs[p]) :=
  x_load hb hi (by simp [DP.bytes, Buf.ofList, hp]) hp64 (by simp [DP.bytes, Buf.ofList, hp])

/-! ## One step -/

/-- Re-establishing the invariant after writing `op` at `p - 1` and moving to `(i', j')`. -/
theorem tinv_next {a b : List (BitVec 8)} {nb : Nat} {VH HH : Buf} {R : Nat → Prop} {st' : State}
    {i j p : Nat} {ops : List Op} {OPS : Buf}
    (hOe : OPS.elt = .u8) (hOs : a.length + b.length ≤ OPS.size) (hip : i + j ≤ p)
    (hpm : p ≤ a.length + b.length) (hlen : ops.length = a.length + b.length - p)
    (hdata : ∀ q (hq : q < ops.length), OPS.data (p + q) = some (.u8 (BitVec.ofNat 8 (opByte ops[q]))))
    (hm : st'.locals "m" = some (N64 a.length)) (hn : st'.locals "n" = some (N64 b.length))
    (ha : st'.arrs "a" = some (DP.bytes a)) (hb : st'.arrs "b" = some (DP.bytes b))
    (hH : 0 < a.length → st'.locals "nb" = some (N64 nb) ∧ st'.arrs "vh" = some VH ∧ st'.arrs "hh" = some HH ∧
      HistOK a b nb b.length 0 VH HH ∧ nb = (a.length - 1) / 64 + 1)
    (i' j' : Nat) (op : Op) (hi' : st'.locals "i" = some (N64 i')) (hj' : st'.locals "j" = some (N64 j'))
    (hp' : st'.locals "p" = some (N64 (p - 1)))
    (hops : st'.arrs "ops" = some (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 (opByte op)))))
    (hdec : i' + j' < i + j) (hii : i' ≤ a.length) (hjj : j' ≤ b.length) (hR : R (i' + j'))
    (hal : Aligns (op :: ops) (a.drop i') (b.drop j')) (hcost : cost (op :: ops) + dpMat a b i' j' = editDist a b) :
    TInv a b nb VH HH R st' := by
  refine ⟨hm, hn, ha, hb, hH, i', j', p - 1, op :: ops, OPS.write (p - 1) (.u8 (BitVec.ofNat 8 (opByte op))),
    hi', hj', hp', hops, by simp [hOe], by simp; omega, hii, hjj, by omega, by omega, hR,
    by simp; omega, fun q hq => ?_, hal, hcost⟩
  cases q with
  | zero => simp
  | succ q =>
    have h1 : p - 1 + (q + 1) ≠ p - 1 := by omega
    have h2 : p - 1 + (q + 1) = p + q := by omega
    rw [Buf.write_data, ite_eq_right_of_eq_false _ _ (eq_false h1), h2, List.getElem_cons_succ]
    exact hdata q (by simp at hq; omega)

theorem cost_cons_M (ops : List Op) : cost (.M :: ops) = cost ops := rfl
theorem cost_cons_X (ops : List Op) : cost (.X :: ops) = cost ops + 1 := rfl
theorem cost_cons_D (ops : List Op) : cost (.D :: ops) = cost ops + 1 := rfl
theorem cost_cons_I (ops : List Op) : cost (.I :: ops) = cost ops + 1 := rfl

set_option maxHeartbeats 1000000 in
/-- One traceback step from a cell with `i + j > 0`: it moves to a cell with
`i + j` smaller by one or two. -/
theorem tb_active (a b : List (BitVec 8)) (nb : Nat) (VH HH : Buf) (hbd : a.length + b.length < 2 ^ 60)
    (hmem : nb * b.length < 2 ^ 60) (R : Nat → Prop) (hpos : ∀ x, R x → 0 < x) (st : State)
    (h : TInv a b nb VH HH R st) :
    ∃ st', exec tbStmt st = some st' ∧ TInv a b nb VH HH (fun y => ∃ x, R x ∧ y < x ∧ x ≤ y + 2) st' := by
  obtain ⟨hm, hn, ha, hb, hH, i, j, p, ops, OPS, hi, hj, hp, hops, hOe, hOs, him, hjn, hip, hpm, hR, hlen, hdata,
    hal, hcost⟩ := h
  have hRn : ∀ y, y < i + j → i + j ≤ y + 2 → (fun y => ∃ x, R x ∧ y < x ∧ x ≤ y + 2) y :=
    fun y h1 h2 => ⟨i + j, hR, h1, h2⟩
  have hz := hpos _ hR
  let S0 := st
  have hi0 : S0.locals "i" = some (N64 i) := by simp [S0, hi]
  have hj0 : S0.locals "j" = some (N64 j) := by simp [S0, hj]
  -- an active step
  have hp1 : 1 ≤ p := by omega
  let S1 := S0.setLocal "p" (N64 (p - 1))
  have E1 : exec ("p" ::= DSL.v "p" - (1 : Expr)) S0 = some S1 :=
    exec_assign_of (ev_sub (x_var (show S0.locals "p" = some (N64 p) by simp [S0, hp])) (ev_lit _ 1) hp1 (by omega))
  have hi1 : S1.locals "i" = some (N64 i) := by simp [S1, hi0]
  have hj1 : S1.locals "j" = some (N64 j) := by simp [S1, hj0]
  have hp1' : S1.locals "p" = some (N64 (p - 1)) := by simp [S1]
  have hops1 : S1.arrs "ops" = some OPS := by simp [S1, S0, hops]
  -- writing the operation byte
  have Wop : ∀ (S : State) (c : Nat), S.locals "p" = some (N64 (p - 1)) → S.arrs "ops" = some OPS →
      exec (DSL.st "ops" (DSL.v "p") (DSL.u8 c)) S = some (S.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 c)))) :=
    fun S c h1 h2 => x_store h2 (x_var h1) rfl (by omega) (by omega) (by simp [Val.ty, hOe])
  -- frame facts shared by all branches
  have frame : ∀ (S : State), (∀ y, y ∉ ["s", "p", "i", "j", "q", "sb"] → S.locals y = st.locals y) →
      (∀ y, y ≠ "ops" → S.arrs y = st.arrs y) →
      S.locals "m" = some (N64 a.length) ∧ S.locals "n" = some (N64 b.length) ∧
      S.arrs "a" = some (DP.bytes a) ∧ S.arrs "b" = some (DP.bytes b) ∧
      (0 < a.length → S.locals "nb" = some (N64 nb) ∧ S.arrs "vh" = some VH ∧ S.arrs "hh" = some HH ∧
        HistOK a b nb b.length 0 VH HH ∧ nb = (a.length - 1) / 64 + 1) := by
    intro S hL hA
    refine ⟨by rw [hL "m" (by simp)]; exact hm, by rw [hL "n" (by simp)]; exact hn,
      by rw [hA "a" (by simp)]; exact ha, by rw [hA "b" (by simp)]; exact hb, fun h0 => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH h0
    exact ⟨by rw [hL "nb" (by simp)]; exact h1, by rw [hA "vh" (by simp)]; exact h2,
      by rw [hA "hh" (by simp)]; exact h3, h4, h5⟩
  have hci := ev_eq (st := S1) (x_var hi1) (ev_lit _ 0) (by omega) (by omega)
  have hcj := ev_eq (st := S1) (x_var hj1) (ev_lit _ 0) (by omega) (by omega)
  by_cases hi00 : i = 0
  · -- insertion at the left border
    subst hi00
    have hjpos : 0 < j := by omega
    let S2 := S1.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 73)))
    let S3 := S2.setLocal "j" (N64 (j - 1))
    have E3 : exec ("j" ::= DSL.v "j" - 1) S2 = some S3 :=
      exec_assign_of (ev_sub (x_var (show S2.locals "j" = some (N64 j) by simp [S2, hj1])) (ev_lit _ 1) (by omega)
        (by omega))
    refine ⟨S3, ?_, ?_⟩
    · simp only [tbStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
      rw [exec_seq_of E1, exec_ite_true (by simpa using hci), exec_seq_of (Wop S1 73 hp1' hops1), E3]
    · obtain ⟨f1, f2, f3, f4, f5⟩ := frame S3 (fun y hy => by
          simp at hy; simp [S3, S2, S1, S0, hy.2.1, hy.2.2.2.1])
        (fun y hy => by simp [S3, S2, S1, S0, hy])
      have hd := List.drop_eq_getElem_cons (l := b) (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hd
      refine tinv_next hOe hOs hip hpm hlen hdata f1 f2 f3 f4 f5 0 (j - 1) .I (by simp [S3, S2, S1, S0, hi])
        (by simp [S3]) (by simp [S3, S2, hp1']) (by simp [S3, S2, opByte]) (by omega) (by omega) (by omega) (hRn _ (by omega) (by omega))
        (by rw [hd]; exact .ins _ hal) ?_
      rw [cost_cons_I, dpMat_zero_left a b _ (by omega)]
      rw [dpMat_zero_left a b _ (by omega)] at hcost; omega
  have hipos : 0 < i := by omega
  have hm0 : 0 < a.length := by omega
  obtain ⟨hnb, hvh, hhh, hHist, hnbv⟩ := hH hm0
  by_cases hj00 : j = 0
  · -- deletion at the top border
    subst hj00
    let S2 := S1.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 68)))
    let S3 := S2.setLocal "i" (N64 (i - 1))
    have E3 : exec ("i" ::= DSL.v "i" - 1) S2 = some S3 :=
      exec_assign_of (ev_sub (x_var (show S2.locals "i" = some (N64 i) by simp [S2, hi1])) (ev_lit _ 1) (by omega)
        (by omega))
    refine ⟨S3, ?_, ?_⟩
    · simp only [tbStmt, DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
      rw [exec_seq_of E1, exec_ite_false (by simpa [hi00] using hci), exec_ite_true (by simpa using hcj),
        exec_seq_of (Wop S1 68 hp1' hops1), E3]
    · obtain ⟨f1, f2, f3, f4, f5⟩ := frame S3 (fun y hy => by
          simp at hy; simp [S3, S2, S1, S0, hy.2.1, hy.2.2.1])
        (fun y hy => by simp [S3, S2, S1, S0, hy])
      have hd := List.drop_eq_getElem_cons (l := a) (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hd
      refine tinv_next hOe hOs hip hpm hlen hdata f1 f2 f3 f4 f5 (i - 1) 0 .D (by simp [S3])
        (by simp [S3, S2, S1, S0, hj]) (by simp [S3, S2, hp1']) (by simp [S3, S2, opByte]) (by omega) (by omega) (by omega) (hRn _ (by omega) (by omega))
        (by rw [hd]; exact .del _ hal) ?_
      rw [cost_cons_D, dpMat_zero_right a b _ (by omega)]
      rw [dpMat_zero_right a b _ (by omega)] at hcost; omega
  -- interior cell
  have hjpos : 0 < j := by omega
  have hnb0 : 0 < nb := by omega
  have hslot := slot_lt (show j - 1 < b.length by omega) (show (i - 1) / 64 < nb by omega)
  let qv := (j - 1) * nb + (i - 1) / 64
  let S2 := S1.setLocal "q" (N64 qv)
  let S3 := S2.setLocal "sb" (N64 ((i - 1) % 64))
  have hnb1 : S1.locals "nb" = some (N64 nb) := by simp [S1, S0, hnb]
  have E2 : exec ("q" ::= (DSL.v "j" - (1 : Expr)) * DSL.v "nb" + ((DSL.v "i" - (1 : Expr)) >>> (6 : Expr))) S1 =
      some S2 := by
    apply exec_assign_of
    have h := ev_add (ev_mul (ev_sub (x_var hj1) (ev_lit _ 1) (by omega) (by omega)) (x_var hnb1))
      (ev_shr (ev_sub (x_var hi1) (ev_lit _ 1) (by omega) (by omega)) (s := 6) (by decide) (by omega))
    rw [show (i - 1) / 2 ^ 6 = (i - 1) / 64 by rfl] at h
    exact h
  have E3 : exec ("sb" ::= (DSL.v "i" - (1 : Expr)) &&& (63 : Expr)) S2 = some S3 :=
    exec_assign_of (x_and63 (ev_sub (x_var (show S2.locals "i" = some (N64 i) by simp [S2, hi1])) (ev_lit _ 1)
      (by omega) (by omega)) (by omega))
  have hi3 : S3.locals "i" = some (N64 i) := by simp [S3, S2, hi1]
  have hj3 : S3.locals "j" = some (N64 j) := by simp [S3, S2, hj1]
  have hp3 : S3.locals "p" = some (N64 (p - 1)) := by simp [S3, S2, hp1']
  have hops3 : S3.arrs "ops" = some OPS := by simp [S3, S2, hops1]
  have hq3 : S3.locals "q" = some (N64 qv) := by simp [S3, S2]
  have hsb3 : S3.locals "sb" = some (N64 ((i - 1) % 64)) := by simp [S3]
  -- the characters
  have hai := x_ld_byte (st := S3) (arr := "a") (by simp [S3, S2, S1, S0, ha])
    (ev_sub (x_var hi3) (ev_lit _ 1) (by omega) (by omega)) (show i - 1 < a.length by omega) (by omega)
  have hbj := x_ld_byte (st := S3) (arr := "b") (by simp [S3, S2, S1, S0, hb])
    (ev_sub (x_var hj3) (ev_lit _ 1) (by omega) (by omega)) (show j - 1 < b.length by omega) (by omega)
  have c3 := x_eqb hai hbj
  -- the history bits
  obtain ⟨hVe, hHe, hVs, hHs, hHd⟩ := hHist
  obtain ⟨xv, yh, hxv, hyh, hbits⟩ := hHd (j - 1) ((i - 1) / 64) (by omega) (by omega)
  have hbit := hbits ((i - 1) % 64) (by omega) (by omega)
  rw [show 64 * ((i - 1) / 64) + (i - 1) % 64 = i - 1 by omega, show j - 1 + 1 = j by omega,
    show i - 1 + 1 = i by omega] at hbit
  have c4 := x_eq1 (x_bitv (x_load (st := S3) (arr := "vh") (by simp [S3, S2, S1, S0, hvh]) (x_var hq3)
    (by omega) (by omega) hxv) hsb3 (by omega))
  have c5 := x_eq1 (x_bitv (x_load (st := S3) (arr := "hh") (by simp [S3, S2, S1, S0, hhh]) (x_var hq3)
    (by omega) (by omega) hyh) hsb3 (by omega))
  rw [hbit.1] at c4
  rw [hbit.2] at c5
  have hda := List.drop_eq_getElem_cons (l := a) (i := i - 1) (by omega)
  have hdb := List.drop_eq_getElem_cons (l := b) (i := j - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hda
  rw [show j - 1 + 1 = j by omega] at hdb
  have hDij : (dpMat a b i j : Int) = D a b (i - 1 + 1) (j - 1 + 1) := by
    simp only [D]; rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
  -- common prefix of the four interior branches
  have pre : ∀ rest : Stmt, exec (DSL.block ["p" ::= DSL.v "p" - (1 : Expr),
      DSL.if_ (DSL.v "i" =ᵤ 0) (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 73), "j" ::= DSL.v "j" - 1])
        (DSL.if_ (DSL.v "j" =ᵤ 0) (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 68), "i" ::= DSL.v "i" - 1])
          (DSL.block ["q" ::= (DSL.v "j" - (1 : Expr)) * DSL.v "nb" + ((DSL.v "i" - (1 : Expr)) >>> (6 : Expr)),
            "sb" ::= (DSL.v "i" - (1 : Expr)) &&& (63 : Expr), rest]))])
      S0 = exec rest S3 := by
    intro rest
    simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
    rw [exec_seq_of E1, exec_ite_false (by simpa [hi00] using hci), exec_ite_false (by simpa [hj00] using hcj),
      exec_seq_of E2, exec_seq_of E3]
  have htb : tbStmt =
      (DSL.block ["p" ::= DSL.v "p" - (1 : Expr),
      DSL.if_ (DSL.v "i" =ᵤ 0) (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 73), "j" ::= DSL.v "j" - 1])
        (DSL.if_ (DSL.v "j" =ᵤ 0) (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 68), "i" ::= DSL.v "i" - 1])
          (DSL.block ["q" ::= (DSL.v "j" - (1 : Expr)) * DSL.v "nb" + ((DSL.v "i" - (1 : Expr)) >>> (6 : Expr)),
            "sb" ::= (DSL.v "i" - (1 : Expr)) &&& (63 : Expr),
            DSL.if_ (DSL.ld "a" (DSL.v "i" - 1) =ᵤ DSL.ld "b" (DSL.v "j" - 1))
              (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 61), "i" ::= DSL.v "i" - 1, "j" ::= DSL.v "j" - 1])
              (DSL.if_ (((DSL.ld "vh" (DSL.v "q") >>> DSL.v "sb") &&& 1) =ᵤ 1)
                (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 68), "i" ::= DSL.v "i" - 1])
                (DSL.if_ (((DSL.ld "hh" (DSL.v "q") >>> DSL.v "sb") &&& 1) =ᵤ 1)
                  (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 73), "j" ::= DSL.v "j" - 1])
                  (DSL.block [DSL.st "ops" (DSL.v "p") (DSL.u8 88), "i" ::= DSL.v "i" - 1,
                    "j" ::= DSL.v "j" - 1])))]))]) := rfl
  rw [htb, pre]
  -- assignments shared by the branches
  have Ei : ∀ S : State, S.locals "i" = some (N64 i) → exec ("i" ::= DSL.v "i" - 1) S =
      some (S.setLocal "i" (N64 (i - 1))) :=
    fun S h => exec_assign_of (ev_sub (x_var h) (ev_lit _ 1) (by omega) (by omega))
  have Ej : ∀ S : State, S.locals "j" = some (N64 j) → exec ("j" ::= DSL.v "j" - 1) S =
      some (S.setLocal "j" (N64 (j - 1))) :=
    fun S h => exec_assign_of (ev_sub (x_var h) (ev_lit _ 1) (by omega) (by omega))
  have fr : ∀ S : State, (∀ y, y ∉ ["s", "p", "i", "j", "q", "sb"] → S.locals y = S3.locals y) →
      (∀ y, y ≠ "ops" → S.arrs y = S3.arrs y) →
      S.locals "m" = some (N64 a.length) ∧ S.locals "n" = some (N64 b.length) ∧
      S.arrs "a" = some (DP.bytes a) ∧ S.arrs "b" = some (DP.bytes b) ∧
      (0 < a.length → S.locals "nb" = some (N64 nb) ∧ S.arrs "vh" = some VH ∧ S.arrs "hh" = some HH ∧
        HistOK a b nb b.length 0 VH HH ∧ nb = (a.length - 1) / 64 + 1) := fun S hL hA => frame S
    (fun y hy => by rw [hL y hy]; simp at hy; simp [S3, S2, S1, S0, hy.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2])
    (fun y hy => by rw [hA y hy]; simp [S3, S2, S1, S0])
  by_cases heq : a[i - 1] = b[j - 1]
  · -- match
    let T1 := S3.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 61)))
    let T2 := T1.setLocal "i" (N64 (i - 1))
    let T3 := T2.setLocal "j" (N64 (j - 1))
    refine ⟨T3, ?_, ?_⟩
    · simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
      rw [exec_ite_true (by simpa [heq] using c3), exec_seq_of (Wop S3 61 hp3 hops3),
        exec_seq_of (Ei T1 (by simp [T1, hi3])), Ej T2 (by simp [T2, T1, hj3])]
    · obtain ⟨f1, f2, f3, f4, f5⟩ := fr T3 (fun y hy => by
          simp at hy; simp [T3, T2, T1, hy.2.2.1, hy.2.2.2.1]) (fun y hy => by simp [T3, T2, T1, hy])
      refine tinv_next hOe hOs hip hpm hlen hdata f1 f2 f3 f4 f5 (i - 1) (j - 1) .M (by simp [T3, T2])
        (by simp [T3]) (by simp [T3, T2, T1, hp3]) (by simp [T3, T2, T1, opByte]) (by omega) (by omega) (by omega) (hRn _ (by omega) (by omega))
        (by rw [hda, hdb, ← heq]; exact .match_ _ hal) ?_
      have := trace_match a b (i - 1) (j - 1) (by omega) (by omega) heq
      rw [cost_cons_M]; simp only [D] at this hDij; omega
  have c3f : eval S3 (DSL.ld "a" (DSL.v "i" - 1) =ᵤ DSL.ld "b" (DSL.v "j" - 1)) = some (.bool false) := by
    simpa [heq] using c3
  by_cases hv : dv a b j (i - 1) = 1
  · -- deletion
    let T1 := S3.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 68)))
    let T2 := T1.setLocal "i" (N64 (i - 1))
    refine ⟨T2, ?_, ?_⟩
    · simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
      rw [exec_ite_false c3f, exec_ite_true (by simpa [hv] using c4), exec_seq_of (Wop S3 68 hp3 hops3),
        Ei T1 (by simp [T1, hi3])]
    · obtain ⟨f1, f2, f3, f4, f5⟩ := fr T2 (fun y hy => by
          simp at hy; simp [T2, T1, hy.2.2.1]) (fun y hy => by simp [T2, T1, hy])
      refine tinv_next hOe hOs hip hpm hlen hdata f1 f2 f3 f4 f5 (i - 1) j .D (by simp [T2])
        (by simp [T2, T1, hj3]) (by simp [T2, T1, hp3]) (by simp [T2, T1, opByte]) (by omega) (by omega) (by omega) (hRn _ (by omega) (by omega))
        (by rw [hda]; exact .del _ hal) ?_
      have := trace_del a b (i - 1) j hv
      rw [cost_cons_D]; simp only [D] at this; rw [show i - 1 + 1 = i by omega] at this; omega
  have c4f : eval S3 (((DSL.ld "vh" (DSL.v "q") >>> DSL.v "sb") &&& 1) =ᵤ 1) = some (.bool false) := by
    simpa [hv] using c4
  by_cases hh : dh a b (j - 1) i = 1
  · -- insertion
    let T1 := S3.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 73)))
    let T2 := T1.setLocal "j" (N64 (j - 1))
    refine ⟨T2, ?_, ?_⟩
    · simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
      rw [exec_ite_false c3f, exec_ite_false c4f, exec_ite_true (by simpa [hh] using c5),
        exec_seq_of (Wop S3 73 hp3 hops3), Ej T1 (by simp [T1, hj3])]
    · obtain ⟨f1, f2, f3, f4, f5⟩ := fr T2 (fun y hy => by
          simp at hy; simp [T2, T1, hy.2.2.2.1]) (fun y hy => by simp [T2, T1, hy])
      refine tinv_next hOe hOs hip hpm hlen hdata f1 f2 f3 f4 f5 i (j - 1) .I (by simp [T2, T1, hi3])
        (by simp [T2]) (by simp [T2, T1, hp3]) (by simp [T2, T1, opByte]) (by omega) (by omega) (by omega) (hRn _ (by omega) (by omega))
        (by rw [hdb]; exact .ins _ hal) ?_
      have := trace_ins a b i (j - 1) hh
      rw [cost_cons_I]; simp only [D] at this; rw [show j - 1 + 1 = j by omega] at this; omega
  -- substitution
  have c5f : eval S3 (((DSL.ld "hh" (DSL.v "q") >>> DSL.v "sb") &&& 1) =ᵤ 1) = some (.bool false) := by
    simpa [hh] using c5
  let T1 := S3.setArr "ops" (OPS.write (p - 1) (.u8 (BitVec.ofNat 8 88)))
  let T2 := T1.setLocal "i" (N64 (i - 1))
  let T3 := T2.setLocal "j" (N64 (j - 1))
  refine ⟨T3, ?_, ?_⟩
  · simp only [DSL.block_def, Stmt.block_cons₂, Stmt.block_one, DSL.if_def]
    rw [exec_ite_false c3f, exec_ite_false c4f, exec_ite_false c5f, exec_seq_of (Wop S3 88 hp3 hops3),
      exec_seq_of (Ei T1 (by simp [T1, hi3])), Ej T2 (by simp [T2, T1, hj3])]
  · obtain ⟨f1, f2, f3, f4, f5⟩ := fr T3 (fun y hy => by
        simp at hy; simp [T3, T2, T1, hy.2.2.1, hy.2.2.2.1]) (fun y hy => by simp [T3, T2, T1, hy])
    refine tinv_next hOe hOs hip hpm hlen hdata f1 f2 f3 f4 f5 (i - 1) (j - 1) .X (by simp [T3, T2])
      (by simp [T3]) (by simp [T3, T2, T1, hp3]) (by simp [T3, T2, T1, opByte]) (by omega) (by omega) (by omega) (hRn _ (by omega) (by omega))
      (by rw [hda, hdb]; exact .subst _ _ heq hal) ?_
    have := trace_subst a b (i - 1) (j - 1) (by omega) (by omega) heq
      (by rw [show j - 1 + 1 = j by omega]; exact hv) (by rw [show i - 1 + 1 = i by omega]; exact hh)
    rw [cost_cons_X]; simp only [D] at this hDij; omega

theorem TInv.mono {a b : List (BitVec 8)} {nb : Nat} {VH HH : Buf} {R R' : Nat → Prop} {st : State}
    (hR : ∀ x, R x → R' x) (h : TInv a b nb VH HH R st) : TInv a b nb VH HH R' st := by
  obtain ⟨h1, h2, h3, h4, h5, i, j, p, ops, OPS, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, i, j, p, ops, OPS, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hR _ h16, h17⟩

theorem TInv.setLocal {a b : List (BitVec 8)} {nb : Nat} {VH HH : Buf} {R : Nat → Prop} {st : State}
    {x : String} (v : Val) (hx : x ∉ ["m", "n", "nb", "i", "j", "p"]) (h : TInv a b nb VH HH R st) :
    TInv a b nb VH HH R (st.setLocal x v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
  obtain ⟨h1, h2, h3, h4, h5, i, j, p, ops, OPS, h6, h7, h8, h9, h10⟩ := h
  refine ⟨by simp [Ne.symm hx1, h1], by simp [Ne.symm hx2, h2], h3, h4, fun h0 => ?_, i, j, p, ops, OPS,
    by simp [Ne.symm hx4, h6], by simp [Ne.symm hx5, h7], by simp [Ne.symm hx6, h8], h9, h10⟩
  obtain ⟨g1, g2⟩ := h5 h0
  exact ⟨by simp [Ne.symm hx3, g1], g2⟩

/-- Pin the predicate of the invariant to the current value of `i + j`. -/
theorem TInv.pin {a b : List (BitVec 8)} {nb : Nat} {VH HH : Buf} {R : Nat → Prop} {st : State}
    (h : TInv a b nb VH HH R st) : ∃ i j, st.locals "i" = some (N64 i) ∧ st.locals "j" = some (N64 j) ∧
      i + j ≤ a.length + b.length ∧ TInv a b nb VH HH (fun x => R x ∧ x = i + j) st := by
  obtain ⟨h1, h2, h3, h4, h5, i, j, p, ops, OPS, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨i, j, h6, h7, by omega,
    h1, h2, h3, h4, h5, i, j, p, ops, OPS, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ⟨h16, rfl⟩, h17⟩

/-- A guarded traceback step (second traceback loop, before step `s` of `L`). -/
theorem tb_guard (a b : List (BitVec 8)) (nb : Nat) (VH HH : Buf) (hbd : a.length + b.length < 2 ^ 60)
    (hmem : nb * b.length < 2 ^ 60) (L s : Nat) (hs : s < L) (st : State)
    (h : TInv a b nb VH HH (fun y => y + s ≤ L) st) :
    ∃ st', exec (DSL.when (0 <ᵤ DSL.v "i" + DSL.v "j") tbStmt) (st.setLocal "s" (N64 s)) = some st' ∧
      TInv a b nb VH HH (fun y => y + (s + 1) ≤ L) st' := by
  obtain ⟨i, j, hi, hj, hij, h0⟩ := (TInv.setLocal (N64 s) (x := "s") (by simp) h).pin
  have hc := ev_lt (st := st.setLocal "s" (N64 s)) (ev_lit _ 0) (ev_add (x_var hi) (x_var hj)) (by omega)
    (by omega)
  have ec : (0 <ᵤ DSL.v "i" + DSL.v "j") = Expr.bin .lt (.lit (N64 0)) (.bin .add (.var "i") (.var "j")) := rfl
  by_cases hz : i + j = 0
  · refine ⟨st.setLocal "s" (N64 s), ?_, h0.mono fun y hy => by obtain ⟨hy1, hy2⟩ := hy; omega⟩
    rw [DSL.when_def, exec_ite_false (by rw [ec, hc]; simp [hz])]
    rfl
  · obtain ⟨st', hx, h'⟩ := tb_active a b nb VH HH hbd hmem _ (fun x hx => by obtain ⟨_, hx2⟩ := hx; omega) _ h0
    refine ⟨st', ?_, h'.mono fun y hy => ?_⟩
    · rw [DSL.when_def, exec_ite_true (by rw [ec, hc]; simp; omega)]
      exact hx
    · obtain ⟨x, hx1, hx2, _⟩ := hy
      obtain ⟨hx4, hx3⟩ := hx1; omega

end LeanHPC.Kernels.Myers
