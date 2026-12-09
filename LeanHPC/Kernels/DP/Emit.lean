/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Emission and differential tests for the DP kernel
-/
import LeanHPC.Kernels.DP.Proof
import LeanHPC.Emit.TestGen

namespace LeanHPC.Kernels.DP

open IR Emit

def kernels : List Emit.Kernel := [
  { func := editDP,
    doc := "lhpc_edit_dp(a, m, b, n, row) = Levenshtein distance of a[0..m) and b[0..n).\n" ++
      "Requires: a has m elements, b has n elements, row has at least m+1 elements\n" ++
      "(workspace, overwritten), m + n + 2 < 2^64, no overlap between row and a, b.\n" ++
      "Verified: LeanHPC.Kernels.DP.editDP_C (with Spec.editDist_isEditDistance)." }
]

def randBytes (n alpha : Nat) (r : Rng) : List (BitVec 8) × Rng := Id.run do
  let mut r := r
  let mut xs : Array (BitVec 8) := #[]
  for _ in [0:n] do
    let (x, r') := r.below alpha
    r := r'
    xs := xs.push (BitVec.ofNat 8 (if alpha > 4 then x else 65 + x))
  return (xs.toList, r)

/-- Pseudo-random test cases.  (The expected values come from the IR semantics;
`editDP_run` proves that they are the edit distances.) -/
def testCases : Except String (List (Func × List TestCase)) := do
  let mut r : Rng := ⟨0x0123456789ABCDEF⟩
  let mut cases : List TestCase := []
  for k in [0:40] do
    let (m, r1) := r.below (k + 3)
    let (n, r2) := r1.below (k + 3)
    let (alpha, r3) := r2.below 4
    let (a, r4) := randBytes m (alpha + 1) r3
    let (b, r5) := randBytes n (alpha + 1) r4
    r := r5
    let args := editArgs a b (Buf.uninit .u64 (m + 1))
    cases := cases ++ [args]
  return [(editDP, cases)]

end LeanHPC.Kernels.DP
