/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Small demonstration kernels

These exercise every IR construct and every integer type of the backend; they
are used by the end-to-end differential tests (`c/test`).
-/
import LeanHPC.IR.DSL
import LeanHPC.Emit.TestGen

namespace LeanHPC.Kernels.Basic

open IR DSL

/-- `Σ x[i]` (mod 2^64). -/
def sumU64 : Func :=
  fn "lhpc_sum_u64" [arr "x" .u64, scalar "n" (.int .u64)] [("s", .int .u64), ("i", .int .u64)]
    (block [
      "s" ::= 0,
      for_ "i" 0 (v "n") ("s" ::= v "s" + ld "x" (v "i"))
    ]) (v "s") (.int .u64)

/-- Number of positions where two byte strings agree. -/
def countEq : Func :=
  fn "lhpc_count_eq" [arr "a" .u8, arr "b" .u8, scalar "n" (.int .u64)]
    [("c", .int .u64), ("i", .int .u64)]
    (block [
      "c" ::= 0,
      for_ "i" 0 (v "n") ("c" ::= v "c" + cast .u64 (ld "a" (v "i") =ᵤ ld "b" (v "i")))
    ]) (v "c") (.int .u64)

/-- In place: `y[i] = a*x[i] + y[i]` on `uint16_t` (wrapping); exercises the
integer-promotion-safe lowering of 16-bit multiplication. -/
def axpyU16 : Func :=
  fn "lhpc_axpy_u16" [scalar "a" (.int .u16), arr "x" .u16, arrMut "y" .u16, scalar "n" (.int .u64)]
    [("i", .int .u64)]
    (for_ "i" 0 (v "n") (st "y" (v "i") (v "a" * ld "x" (v "i") + ld "y" (v "i"))))
    (u64 0) (.int .u64)

/-- Mixed operations on all widths: returns a checksum; exercises shifts,
division, remainder, complement, negation, select and casts. -/
def mix : Func :=
  fn "lhpc_mix" [arr "x" .u32, scalar "n" (.int .u64), arrMut "out" .u8]
    [("h", .int .u32), ("i", .int .u64), ("t", .int .u32), ("b", .int .u8)]
    (block [
      "h" ::= u32 2166136261,
      for_ "i" 0 (v "n") (block [
        "t" ::= ld "x" (v "i"),
        "h" ::= (v "h" ^^^ v "t") * u32 16777619,
        "h" ::= v "h" ^^^ (v "h" >>> u32 13),
        "b" ::= cast .u8 (v "h"),
        "b" ::= sel (lt (v "b") (u8 128)) (-(v "b")) (~~~(v "b") / u8 3 + v "b" % u8 7),
        "b" ::= v "b" <<< (cast .u8 (v "i") % u8 8),
        st "out" (v "i") (v "b")
      ])
    ]) (cast .u64 (v "h")) (.int .u64)

def kernels : List Emit.Kernel := [
  { func := sumU64, doc := "lhpc_sum_u64(x, n) = sum of x[0..n) modulo 2^64.\nRequires: x has n elements." },
  { func := countEq, doc := "lhpc_count_eq(a, b, n) = #{ i < n | a[i] = b[i] }.\nRequires: a, b have n elements." },
  { func := axpyU16, doc := "lhpc_axpy_u16(a, x, y, n): y[i] := a*x[i] + y[i] (mod 2^16) for i < n.\nRequires: x, y have n elements and y does not overlap x. Returns 0." },
  { func := mix, doc := "lhpc_mix(x, n, out): test kernel mixing all operators; writes out[0..n), returns a hash.\nRequires: x, out have n elements." }
]

end LeanHPC.Kernels.Basic

namespace LeanHPC.Kernels.Basic
open IR Emit

def randBuf (elt : IntTy) (n : Nat) (r : Rng) (bound : Nat := 2 ^ elt.width) : Buf × Rng := Id.run do
  let mut r := r
  let mut xs : Array Val := #[]
  for _ in [0:n] do
    let (x, r') := r.below bound
    r := r'
    xs := xs.push (Val.ofNat elt x)
  return (Buf.ofList elt xs.toList, r)

/-- Pseudo-random differential test cases for the demo kernels. -/
def testCases : List (Func × List TestCase) := Id.run do
  let mut r : Rng := ⟨0x9E3779B97F4A7C15⟩
  let mut sumT : List TestCase := []
  let mut cntT : List TestCase := []
  let mut axpyT : List TestCase := []
  let mut mixT : List TestCase := []
  for k in [0:12] do
    let n := k * 7 % 40
    let (x, r1) := randBuf .u64 n r
    sumT := sumT ++ [[.array x, .scalar (.u64 (BitVec.ofNat 64 n))]]
    let (a, r2) := randBuf .u8 n r1 4
    let (b, r3) := randBuf .u8 n r2 4
    cntT := cntT ++ [[.array a, .array b, .scalar (.u64 (BitVec.ofNat 64 n))]]
    let (s, r4) := r3.below 65536
    let (x16, r5) := randBuf .u16 n r4
    let (y16, r6) := randBuf .u16 n r5
    axpyT := axpyT ++ [[.scalar (.u16 (BitVec.ofNat 16 s)), .array x16, .array y16,
      .scalar (.u64 (BitVec.ofNat 64 n))]]
    let (x32, r7) := randBuf .u32 n r6
    mixT := mixT ++ [[.array x32, .scalar (.u64 (BitVec.ofNat 64 n)), .array (Buf.uninit .u8 n)]]
    r := r7
  return [(sumU64, sumT), (countEq, cntT), (axpyU16, axpyT), (mix, mixT)]

end LeanHPC.Kernels.Basic
