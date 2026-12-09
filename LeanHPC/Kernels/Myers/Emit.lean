/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Emission and differential tests for the Myers kernel
-/
import LeanHPC.Kernels.Myers.Kernel
import LeanHPC.Kernels.Myers.BandKernel
import LeanHPC.Kernels.Myers.PruneKernel
import LeanHPC.Kernels.Myers.X8Kernel
import LeanHPC.Kernels.Myers.PathKernel
import LeanHPC.Kernels.DP.Emit

namespace LeanHPC.Kernels.Myers

open IR Emit

def kernels : List Emit.Kernel := [
  { func := myers,
    doc := "lhpc_myers(a, m, b, n, peq, pv, mv) = Levenshtein distance of a[0..m) and b[0..n),\n" ++
      "computed with Myers/Hyyro bit-parallel blocks (nb = ceil(m/64) blocks per column).\n" ++
      "Requires: a has m elements, b has n elements; workspaces peq >= 256*nb, pv >= nb,\n" ++
      "mv >= nb elements, pairwise disjoint and disjoint from a, b; m + n < 2^60.\n" ++
      "Verified: LeanHPC.Kernels.Myers.myers_C." },
  { func := myersBand,
    doc := "lhpc_myers_band(a, m, b, n, peq, pv, mv): same contract and result as lhpc_myers,\n" ++
      "computed in Ukkonen's band |i-j| + |(m-n)-(i-j)| <= k with k = |m-n| + 64, 2(|m-n| + 64), ...\n" ++
      "until the banded score is <= k. Time O((d + |m-n| + 64) * n / 64) for distance d.\n" ++
      "Verified: LeanHPC.Kernels.Myers.myersBand_C." },
  { func := myersPrune,
    doc := "lhpc_myers_prune(a, m, b, n, peq, pv, mv, sc): same result as lhpc_myers; one more workspace\n" ++
      "sc >= nb elements (disjoint from the others). Band doubling as in lhpc_myers_band; rounds with\n" ++
      "k >= 256 also drop blocks whose score shows that they hold no cell of cost <= k, and stop early\n" ++
      "when no such cell is left.\n" ++
      "Verified: LeanHPC.Kernels.Myers.myersPrune_C." },
  { func := myersX8,
    doc := "lhpc_myers_x8(a, m, b, n, peq, pv, mv, hv, res): eight alignments at once, vectorised.\n" ++
      "a holds 8 patterns of length m back to back; afterwards res[l] = Levenshtein distance of\n" ++
      "a[l*m..l*m+m) and b[0..n) for l < 8. Returns 0. Workspaces peq >= 2048*nb, pv >= 8*nb,\n" ++
      "mv >= 8*nb, hv >= 32, res >= 8 elements (nb = ceil(m/64)), pairwise disjoint and disjoint\n" ++
      "from a, b; m + n < 2^56.\n" ++
      "Verified: LeanHPC.Kernels.Myers.myersX8_C." },
  { func := myersPath,
    doc := "lhpc_myers_path(a, m, b, n, peq, pv, mv, vh, hh, ops): optimal alignment. Returns p; afterwards\n" ++
      "ops[p..m+n) is an alignment of a[0..m) and b[0..n) of minimum unit cost, one byte per operation:\n" ++
      "'=' match, 'X' substitution, 'D' deletion (consumes a), 'I' insertion (consumes b).\n" ++
      "Workspaces peq >= 256*nb, pv >= nb, mv >= nb, vh >= nb*n, hh >= nb*n (nb = ceil(m/64)), ops >= m+n,\n" ++
      "pairwise disjoint and disjoint from a, b; m + n < 2^60, nb*n < 2^60.\n" ++
      "Verified: LeanHPC.Kernels.Myers.myersPath_C." }
]

def myersArgs (a b : List (BitVec 8)) : List Arg :=
  let nb := (a.length + 63) / 64
  [.array (DP.bytes a), .scalar (.u64 (BitVec.ofNat 64 a.length)), .array (DP.bytes b),
   .scalar (.u64 (BitVec.ofNat 64 b.length)),
   .array (Buf.uninit .u64 (256 * nb)), .array (Buf.uninit .u64 nb), .array (Buf.uninit .u64 nb)]

/-- Size of the first (array) argument. -/
def arrSize (args : List Arg) : Nat :=
  match args with
  | .array A :: _ => A.size
  | _ => 0

/-- Arguments of `lhpc_myers_prune` (one more workspace). -/
def myersArgs8 (a b : List (BitVec 8)) : List Arg :=
  myersArgs a b ++ [.array (Buf.uninit .u64 ((a.length + 63) / 64))]

/-- Pseudo-random test cases covering 0..4 blocks, block boundaries and
alphabets of size 1..4 and 256. -/
def testCases : List (Func × List TestCase) := Id.run do
  let mut r : Rng := ⟨0xFEDCBA9876543210⟩
  let mut cases : List TestCase := []
  let lens := [0, 1, 2, 63, 64, 65, 127, 128, 129, 200]
  for k in [0:30] do
    let (i1, r1) := r.below lens.length
    let (d, r2) := r1.below 9
    let (n, r3) := r2.below 150
    let (alpha, r4) := r3.below 5
    let m := lens[i1]! + d / 3
    let alpha := if alpha = 4 then 255 else alpha + 1
    let (a, r5) := DP.randBytes m alpha r4
    let (b, r6) := DP.randBytes (if k % 5 = 0 then m else n) alpha r5
    r := r6
    cases := cases ++ [myersArgs a b]
  -- larger, partly similar inputs: several doubling rounds and moving bands
  let mut bcases : List TestCase := []
  for k in [0:12] do
    let (m, r1) := r.below 700
    let (alpha, r2) := r1.below 4
    let (a, r3) := DP.randBytes (m + 1) (alpha + 1) r2
    let (cut, r4) := r3.below (m + 2)
    let (tailLen, r5) := r4.below 300
    let (tl, r6) := DP.randBytes tailLen (alpha + 1) r5
    let (c, r7) := DP.randBytes (m + 1 + tailLen % 20) 4 r6
    let a := if k % 3 = 0 then (DP.randBytes (m + 1) 4 r2).1 else a
    let b := if k % 3 = 0 then c else a.take cut ++ tl
    r := r7
    bcases := bcases ++ [myersArgs a b]
  -- long inputs with large distances: pruned rounds (threshold >= 256)
  let mut pcases : List TestCase := []
  for k in [0:10] do
    let (m, r1) := r.below 900
    let (a, r2) := DP.randBytes (m + 200) 4 r1
    let (cut, r3) := r2.below (m + 200)
    let (tl, r4) := DP.randBytes (400 + k * 40) 4 r3
    let (c, r5) := DP.randBytes (m / 2 + 100) 4 r4
    let b := if k % 3 = 0 then c else if k % 3 = 1 then a.take cut ++ tl else (a.drop (cut / 2)).take 700
    r := r5
    pcases := pcases ++ [myersArgs8 a b]
  let all := (cases ++ bcases).map (fun args => args ++ [.array (Buf.uninit .u64 ((arrSize args + 63) / 64))])
  -- eight patterns of equal length against one text
  let mut xcases : List TestCase := []
  for k in [0:14] do
    let (m, r1) := r.below (if k < 4 then 3 else 300)
    let (n, r2) := r1.below 200
    let (alpha, r3) := r2.below 4
    let (base, r4) := DP.randBytes m (alpha + 1) r3
    let (b, r5) := DP.randBytes (if k % 2 = 0 then m else n) (alpha + 1) r4
    let mut pats : List (BitVec 8) := []
    let mut rr := r5
    for l in [0:8] do
      let (cut, q1) := rr.below (m + 1)
      let (fresh, q2) := DP.randBytes (m - cut) (alpha + 1) q1
      rr := q2
      pats := pats ++ (if l % 3 = 0 then (base.take cut ++ fresh) else if l % 3 = 1 then fresh ++ base.drop (m - cut)
        else (DP.randBytes m (alpha + 1) q1).1).take m
    r := rr
    let nb := (m + 63) / 64
    xcases := xcases ++ [[.array (DP.bytes pats), .scalar (.u64 (BitVec.ofNat 64 m)), .array (DP.bytes b),
      .scalar (.u64 (BitVec.ofNat 64 b.length)), .array (Buf.uninit .u64 (2048 * nb)),
      .array (Buf.uninit .u64 (8 * nb)), .array (Buf.uninit .u64 (8 * nb)), .array (Buf.uninit .u64 32),
      .array (Buf.uninit .u64 8)]]
  let pathArgs := fun (args : List Arg) => match args with
    | [.array A, .scalar sm, .array B, .scalar sn, p1, p2, p3] =>
      let nb := (A.size + 63) / 64
      [.array A, .scalar sm, .array B, .scalar sn, p1, p2, p3, .array (Buf.uninit .u64 (nb * B.size)),
       .array (Buf.uninit .u64 (nb * B.size)), .array (Buf.uninit .u8 (A.size + B.size))]
    | other => other
  return [(myers, cases), (myersBand, cases ++ bcases), (myersPrune, all ++ pcases), (myersX8, xcases),
    (myersPath, (cases ++ bcases).map pathArgs)]

end LeanHPC.Kernels.Myers
