/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# SIMD smoke kernels (Core IR, v2 features)

* `lcpSwarOrSimd` — longest common prefix of two byte strings:

  ```
  uint64_t lhpc_lcp_simd(const uint8_t *a, const uint8_t *b, uint64_t n)
  ```

  32-byte blocks are compared with `vcmpeq_u8` + `vmovemask_u8` in an
  early-exit loop (`loopCond`); the first mismatch inside the failing block is
  located with a guarded `ctz64`; the remaining `n mod 32` bytes are scanned by
  a scalar early-exit loop.

* `wfaNextOrSatStep` — one vectorised step in the style of the wavefront
  alignment recurrences:

  ```
  uint32_t lhpc_wfa_step(const uint32_t *om, const uint32_t *oi, const uint32_t *od,
                         uint32_t *out, uint8_t *sc, uint8_t pen)
  ```

  `out[j] = max(om[j] + 1, oi[j], od[j])` on 8 signed 32-bit lanes, and
  `sc[j] = min(sc[j] + pen, 255)` on 32 bytes; returns the maximum new score.

* `simdProbe` — applies every builtin once; used only by the differential
  tests, to check `leanhpc_intrinsics.h` against the operator table.
-/
import LeanHPC.IR.DSL

namespace LeanHPC.Kernels.SmokeSimd

open IR DSL Vec

/-! ## Longest common prefix -/

/-- `0xFFFFFFFF` -/
def ones32 : Expr := u32 4294967295

/-- Block loop body: compare block `k`. -/
def lcpBlock : Stmt := block [
  vset "e" (vbin .cmpeq_u8 (vld "a" (v "k" <<< (5 : Expr))) (vld "b" (v "k" <<< (5 : Expr)))),
  "m" ::= vred .movemask_u8 "e"
]

/-- Scalar tail, run when all full blocks are equal. -/
def lcpTail : Stmt := block [
  "base" ::= v "nb" <<< (5 : Expr),
  forWhile "j" 0 (v "n" - v "base") (ld "a" (v "base" + v "j") =ᵤ ld "b" (v "base" + v "j")) .skip,
  "r" ::= v "base" + v "j"
]

def lcpBody : Stmt := block [
  "nb" ::= v "n" >>> (5 : Expr),
  "m" ::= ones32,
  -- the condition checks the mask of the previous block
  forWhile "k" 0 (v "nb") (v "m" =ᵤ ones32) lcpBlock,
  if_ (v "m" ≠ᵤ ones32)
    -- block `k - 1` differs; `~m ≠ 0`, so `ctz64` is defined
    ("r" ::= ((v "k" - 1) <<< (5 : Expr)) + ctz64 (cast .u64 (~~~(v "m"))))
    lcpTail
]

def lcpSwarOrSimd : Func :=
  fnv "lhpc_lcp_simd" [arr "a" .u8, arr "b" .u8, scalar "n" (.int .u64)]
    [("nb", .int .u64), ("m", .int .u32), ("k", .int .u64), ("r", .int .u64), ("base", .int .u64),
     ("j", .int .u64)]
    ["e"] lcpBody (v "r") (.int .u64)

/-! ## Wavefront step -/

def wfaBody : Stmt := block [
  vset "o" (vbin .max_i32 (vbin .max_i32 (vbin .add_i32 (vld "om" 0) (vsplat .u32 (u32 1))) (vld "oi" 0))
    (vld "od" 0)),
  vst "out" 0 (vv "o"),
  vset "s" (vbin .adds_u8 (vld "sc" 0) (vsplat .u8 (v "pen"))),
  vst "sc" 0 (vv "s")
]

def wfaNextOrSatStep : Func :=
  fnv "lhpc_wfa_step"
    [arr "om" .u32, arr "oi" .u32, arr "od" .u32, arrMut "out" .u32, arrMut "sc" .u8, scalar "pen" (.int .u8)]
    [] ["o", "s"] wfaBody (vred .hmax_u8 "s") (.int .u32)

/-! ## Header probe -/

/-- Vector sources fed to every reduction. -/
def probeSources : List VExpr :=
  [vv "va", vv "vb", vv "vc", vbin .cmpgt_i8 (vv "va") (vv "vb"), vbin .max_i32 (vv "va") (vv "vb")]

def probeBody : Stmt :=
  let nB := VBinOp.all.length
  let nU := VUnOp.all.length
  let nR := VReduceOp.all.length
  let bins := (VBinOp.all.zipIdx).map (fun (op, k) => vst "out" (u64 (32 * k)) (vbin op (vv "va") (vv "vb")))
  let uns := (VUnOp.all.zipIdx).map (fun (op, k) => vst "out" (u64 (32 * (nB + 1 + k))) (vun op (vv "va")))
  let baseSplat := nB + 1 + nU
  let reds := (probeSources.zipIdx).flatMap (fun (src, s) =>
    (VReduceOp.all.zipIdx).flatMap (fun (op, r) =>
      [vset "t" src, st "red" (u64 (nR * s + r)) (vred op "t")]))
  block ([vset "va" (vld "a" 0), vset "vb" (vld "b" 0), vset "vc" (vld "c" 0)] ++ bins ++
    [vst "out" (u64 (32 * nB)) (vtern .blendv_u8 (vv "va") (vv "vb") (vv "vc"))] ++ uns ++ [
    vst "out" (u64 (32 * (baseSplat + 0))) (vsplat .u8 (cast .u8 (v "x"))),
    vst "out" (u64 (32 * (baseSplat + 1))) (vsplat .u16 (cast .u16 (v "x"))),
    vst "out" (u64 (32 * (baseSplat + 2))) (vsplat .u32 (cast .u32 (v "x"))),
    vst "out" (u64 (32 * (baseSplat + 3))) (vsplat .u64 (v "x")),
    vst "o16" 0 (vbin .xor (vld "h" 0) (vv "vb")),
    vst "o32" 0 (vbin .xor (vld "w" 0) (vv "vb")),
    vst "o64" 0 (vbin .xor (vld "q" 0) (vv "vb"))
  ] ++ reds)

/-- Every builtin applied once; the return value combines the scalar builtins
(`ctz64`/`clz64` on arguments that are never zero). -/
def simdProbe : Func :=
  fnv "lhpc_simd_probe"
    [arr "a" .u8, arr "b" .u8, arr "c" .u8, arr "h" .u16, arr "w" .u32, arr "q" .u64,
     arrMut "out" .u8, arrMut "o16" .u16, arrMut "o32" .u32, arrMut "o64" .u64, arrMut "red" .u32,
     scalar "x" (.int .u64)]
    [] ["va", "vb", "vc", "t"] probeBody
    (popcnt64 (v "x") + (ctz64 (v "x" ||| u64 9223372036854775808) <<< (8 : Expr)) +
      (clz64 (v "x" ||| (1 : Expr)) <<< (16 : Expr)))
    (.int .u64)

end LeanHPC.Kernels.SmokeSimd
