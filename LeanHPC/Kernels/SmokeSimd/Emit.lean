/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Emission and differential tests for the SIMD smoke kernels

The expected values are computed by the IR semantics (`IR.Fast.run`), whose
vector operators are the table `LeanHPC.Vec`.  Comparing them with the C code
therefore checks `leanhpc_intrinsics.h` against that table, in each of its
modes (native AVX2, SIMDe, portable C).  `simdProbe` applies every builtin.
-/
import LeanHPC.Kernels.SmokeSimd.Proof
import LeanHPC.Emit.TestGen

namespace LeanHPC.Kernels.SmokeSimd

open IR Emit

def kernels : List Emit.Kernel := [
  { func := lcpSwarOrSimd,
    doc := "lhpc_lcp_simd(a, b, n) = length of the longest common prefix of a[0..n) and b[0..n).\n" ++
      "Requires: a and b have at least n elements.\n" ++
      "Verified: LeanHPC.Kernels.SmokeSimd.lcp_C." },
  { func := wfaNextOrSatStep,
    doc := "lhpc_wfa_step(om, oi, od, out, sc, pen): out[j] = max(om[j] + 1, oi[j], od[j]) (signed,\n" ++
      "wrapping +1) for j < 8; sc[j] = min(sc[j] + pen, 255) for j < 32; returns max_j sc[j].\n" ++
      "Requires: om, oi, od, out have at least 8 elements, sc at least 32; out does not overlap.\n" ++
      "Verified: LeanHPC.Kernels.SmokeSimd.wfa_C." },
  { func := simdProbe,
    doc := "Test probe: applies every lhpc_* builtin once (not a library function)." }
]

def randList (n bound : Nat) (r : Rng) : List Nat × Rng := Id.run do
  let mut r := r
  let mut xs : Array Nat := #[]
  for _ in [0:n] do
    let (x, r') := r.below bound
    r := r'
    xs := xs.push x
  return (xs.toList, r)

def bufOf (elt : IntTy) (xs : List Nat) : Buf := Buf.ofList elt (xs.map (Val.ofNat elt))

/-- Byte patterns that hit the saturation and sign boundaries. -/
def specialBytes : List (List Nat) :=
  [List.replicate 32 0, List.replicate 32 255, List.replicate 32 128, List.replicate 32 127,
   (List.range 32).map (fun j => if j % 2 = 0 then 0 else 128),
   (List.range 32).map (fun j => j * 8), (List.range 32).map (fun j => 255 - j)]

def lcpCases (r : Rng) : List TestCase × Rng := Id.run do
  let mut r := r
  let mut cs : List TestCase := []
  for k in [0:60] do
    let (len, r1) := r.below (if k < 20 then 40 else 300)
    let (a, r2) := randList len (if k % 3 = 0 then 2 else 256) r1
    let (p, r3) := r2.below (len + 2)
    let (d, r4) := r3.below 255
    let b := a.mapIdx (fun i x => if i = p then (x + d + 1) % 256 else x)
    let (cut, r5) := r4.below (len + 1)
    r := r5
    let n := if k % 4 = 0 then cut else len
    cs := cs ++ [lcpArgs (a.map (BitVec.ofNat 8)) (b.map (BitVec.ofNat 8)) n]
  return (cs, r)

def wfaCases (r : Rng) : List TestCase × Rng := Id.run do
  let mut r := r
  let mut cs : List TestCase := []
  for k in [0:40] do
    let (om, r1) := randList 8 (2 ^ 32) r
    let (oi, r2) := randList 8 (2 ^ 32) r1
    let (od, r3) := randList 8 (2 ^ 32) r2
    let (sc, r4) := randList 32 256 r3
    let (pen, r5) := r4.below 256
    r := r5
    let om := if k % 5 = 0 then om.map (fun x => if x % 2 = 0 then 2147483647 else x) else om
    let sc := if k < specialBytes.length then specialBytes[k]! else sc
    cs := cs ++ [wfaArgs (om.map (BitVec.ofNat 32)) (oi.map (BitVec.ofNat 32)) (od.map (BitVec.ofNat 32))
      (Buf.uninit .u32 8) (sc.map (BitVec.ofNat 8)) (BitVec.ofNat 8 pen)]
  return (cs, r)

def probeCases (r : Rng) : List TestCase × Rng := Id.run do
  let mut r := r
  let mut cs : List TestCase := []
  for k in [0:120] do
    let (a, r1) := randList 32 256 r
    let (b, r2) := randList 32 256 r1
    let (c, r3) := randList 32 256 r2
    let (h, r4) := randList 16 (2 ^ 16) r3
    let (w, r5) := randList 8 (2 ^ 32) r4
    let (q, r6) := randList 4 (2 ^ 64) r5
    let (x, r7) := r6.below (2 ^ 64)
    r := r7
    let ns := specialBytes.length
    let a := if k < ns then specialBytes[k]! else a
    let b := if k < ns * ns then specialBytes[k % ns]! else b
    let x := if k % 7 = 0 then 0 else x
    let nOut := Vec.VBinOp.all.length + 1 + Vec.VUnOp.all.length + 4
    let nRed := probeSources.length * Vec.VReduceOp.all.length
    cs := cs ++ [[.array (bufOf .u8 a), .array (bufOf .u8 b), .array (bufOf .u8 c), .array (bufOf .u16 h),
      .array (bufOf .u32 w), .array (bufOf .u64 q), .array (Buf.uninit .u8 (32 * nOut)),
      .array (Buf.uninit .u16 16), .array (Buf.uninit .u32 8), .array (Buf.uninit .u64 4),
      .array (Buf.uninit .u32 nRed), .scalar (.u64 (BitVec.ofNat 64 x))]]
  return (cs, r)

def testCases : List (Func × List TestCase) :=
  let r : Rng := ⟨0x5EED5EED12345678⟩
  let (l, r) := lcpCases r
  let (w, r) := wfaCases r
  let (p, _) := probeCases r
  [(lcpSwarOrSimd, l), (wfaNextOrSatStep, w), (simdProbe, p)]

end LeanHPC.Kernels.SmokeSimd
