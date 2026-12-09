/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Lane-parallel Myers: eight patterns against one text (Core IR)

```
uint64_t lhpc_myers_x8(const uint8_t *a /* 8*m */, uint64_t m, const uint8_t *b, uint64_t n,
                       uint64_t *peq /* >= 2048*nb */, uint64_t *pv /* >= 8*nb */,
                       uint64_t *mv /* >= 8*nb */, uint64_t *hv /* >= 32 */, uint64_t *res /* >= 8 */)
```
Lane `l < 8` aligns the pattern `a[l*m .. l*m+m)` with the common text
`b[0..n)`; afterwards `res[l]` is their edit distance.  All per-lane data is
interleaved (`pv[8k + l]`, `peq[8 (c nb + k) + l]`, carries in `hv[l]`,
`hv[8+l]`, last horizontal deltas in `hv[16+l]`, `hv[24+l]`), so the lane loop
`for l in 0..8` is a straight-line loop over consecutive words, which gcc and
clang compile to AVX2/AVX-512 vector code.  The block computation is the same
`blockStmt` as in `lhpc_myers`.
-/
import LeanHPC.Kernels.Myers.Kernel

namespace LeanHPC.Kernels.Myers

open IR DSL

/-- One lane of one block: block `k` (`kk = 8k`) of lane `l`. -/
def laneStmt : Stmt := block [
  "idx" ::= v "kk" + v "l",
  "hp" ::= ld "hv" (v "l"),
  "hn" ::= ld "hv" (v "l" + 8),
  blockStmt (v "idx"),
  st "hv" (v "l") (v "ph" >>> 63),
  st "hv" (v "l" + 8) (v "mh" >>> 63),
  st "hv" (v "l" + 16) (v "ph"),
  st "hv" (v "l" + 24) (v "mh")
]

/-- One block for all eight lanes. -/
def x8BlockStmt : Stmt := block [
  "kk" ::= v "k" <<< 3,
  for_ "l" 0 8 laneStmt
]

/-- Column step for character `b[j]`, all lanes. -/
def x8ColumnStmt : Stmt := block [
  "base" ::= (cast .u64 (ld "b" (v "j")) * v "nb") <<< 3,
  for_ "l" 0 8 (block [st "hv" (v "l") 1, st "hv" (v "l" + 8) 0]),
  for_ "k" 0 (v "nb") x8BlockStmt,
  for_ "l" 0 8 (st "res" (v "l")
    ((ld "res" (v "l") + ((ld "hv" (v "l" + 16) >>> v "lb") &&& 1)) - ((ld "hv" (v "l" + 24) >>> v "lb") &&& 1)))
]

/-- Interleaved match table: word `8 (c nb + k) + l` has bit `t` set iff `a[l m + 64 k + t] = c`. -/
def x8PeqStmt : Stmt := block [
  for_ "t" 0 (v "nb" * 2048) (st "peq" (v "t") 0),
  for_ "l" 0 8 (block [
    "lm" ::= v "l" * v "m",
    for_ "i" 0 (v "m") (block [
      "idx" ::= ((cast .u64 (ld "a" (v "lm" + v "i")) * v "nb" + (v "i" >>> 6)) <<< 3) + v "l",
      st "peq" (v "idx") (ld "peq" (v "idx") ||| (1 <<< (v "i" &&& 63)))
    ])
  ])
]

def myersX8Body : Stmt := block [
  for_ "l" 0 8 (st "res" (v "l") (v "n")),
  when (0 <ᵤ v "m") (block [
    "nb" ::= ((v "m" - 1) >>> 6) + 1,
    "lb" ::= (v "m" - 1) &&& 63,
    x8PeqStmt,
    for_ "k" 0 (v "nb" <<< 3) (block [st "pv" (v "k") (~~~0), st "mv" (v "k") 0]),
    for_ "l" 0 8 (st "res" (v "l") (v "m")),
    for_ "j" 0 (v "n") x8ColumnStmt
  ])
]

def myersX8 : Func :=
  fn "lhpc_myers_x8"
    [arr "a" .u8, scalar "m" (.int .u64), arr "b" .u8, scalar "n" (.int .u64),
     arrMut "peq" .u64, arrMut "pv" .u64, arrMut "mv" .u64, arrMut "hv" .u64, arrMut "res" .u64]
    (["nb", "lb", "t", "l", "lm", "i", "idx", "k", "kk", "j", "base", "hp", "hn",
      "pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp"].map (·, .int .u64))
    myersX8Body (0 : Expr) (.int .u64)

end LeanHPC.Kernels.Myers
