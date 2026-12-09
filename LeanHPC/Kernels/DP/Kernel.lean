/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Rolling-array edit distance DP kernel (Core IR)

```
uint64_t lhpc_edit_dp(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                      uint64_t *row /* at least m+1 cells, workspace */)
```
computes the global unit-cost edit distance of `a[0..m)` and `b[0..n)` with a
single row of `m+1` cells updated in place (the column of the DP matrix for the
current prefix of `b`).
-/
import LeanHPC.IR.DSL

namespace LeanHPC.Kernels.DP

open IR DSL

/-- `min x y` on `u64` expressions. -/
def minE (x y : Expr) : Expr := sel (x <ᵤ y) x y

def body_inner : Stmt := block [
  "up" ::= ld "row" (v "i" + 1),
  -- branch-free: `diag + [a[i] ≠ b[j]]`
  "c" ::= v "diag" + cast .u64 (ld "a" (v "i") ≠ᵤ ld "b" (v "j")),
  "c" ::= minE (v "up" + 1) (v "c"),
  "c" ::= minE (ld "row" (v "i") + 1) (v "c"),
  "diag" ::= v "up",
  st "row" (v "i" + 1) (v "c")
]

def body_outer : Stmt := block [
  "diag" ::= ld "row" 0,
  st "row" 0 (v "j" + 1),
  for_ "i" 0 (v "m") body_inner
]

def editDP : Func :=
  fn "lhpc_edit_dp"
    [arr "a" .u8, scalar "m" (.int .u64), arr "b" .u8, scalar "n" (.int .u64), arrMut "row" .u64]
    [("i", .int .u64), ("j", .int .u64), ("diag", .int .u64), ("up", .int .u64), ("c", .int .u64)]
    (block [
      for_ "i" 0 (v "m" + 1) (st "row" (v "i") (v "i")),
      for_ "j" 0 (v "n") body_outer
    ])
    (ld "row" (v "m")) (.int .u64)

end LeanHPC.Kernels.DP
