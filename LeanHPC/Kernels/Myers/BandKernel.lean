/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Banded Myers/Hyyrö kernel with Ukkonen band doubling (Core IR)

```
uint64_t lhpc_myers_band(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                         uint64_t *peq /* >= 256*nb */, uint64_t *pv /* >= nb */, uint64_t *mv /* >= nb */)
```
Same contract and result as `lhpc_myers`.  For a threshold `kt ≥ |m - n|`,
column `j` only computes the blocks `fb(j) … lb(j)` that cover the rows `i`
with `|i - j| + |(m - n) - (i - j)| ≤ kt` (Ukkonen's band).  Cells above the
band are treated as having horizontal delta `+1` (incoming `hp = 1`), cells
below as having vertical delta `+1` (blocks start as `pv = ~0, mv = 0`).  The
resulting score is an upper bound of the edit distance that is exact when it is
`≤ kt` (`Algo.Myers.Band`); otherwise `kt` is doubled.
-/
import LeanHPC.Kernels.Myers.Kernel
import LeanHPC.Kernels.DP.Kernel

namespace LeanHPC.Kernels.Myers

open IR DSL

def maxE (x y : Expr) : Expr := sel (x <ᵤ y) y x

/-- Column step for character `b[j]` in the band of half-widths `qlo`, `qhi`. -/
def bandColumnStmt : Stmt := block [
  "jj" ::= v "j" + 1,
  "fb" ::= (maxE 1 (sel (v "qlo" <ᵤ v "jj") (v "jj" - v "qlo") 0) - 1) >>> 6,
  "last" ::= (DP.minE (v "m") (v "jj" + v "qhi") - 1) >>> 6,
  "botn" ::= DP.minE ((v "last" + 1) <<< (6 : Expr)) (v "m"),
  "score" ::= v "score" + (v "botn" - v "bot"),
  "bot" ::= v "botn",
  "base" ::= cast .u64 (ld "b" (v "j")) * v "nb",
  "hp" ::= 1,
  "hn" ::= 0,
  for_ "k" (v "fb") (v "last") fullBlockStmt,
  blockStmt (v "last"),
  "lb" ::= (v "bot" - 1) - (v "last" <<< (6 : Expr)),
  scoreStmt
]

/-- One round of the doubling loop with threshold `kt`. -/
def bandRoundStmt : Stmt := block [
  "p" ::= (v "kt" - v "diff") >>> 1,
  "qlo" ::= v "p" + v "xlo",
  "qhi" ::= v "p" + v "xhi",
  for_ "k" 0 (v "nb") (block [st "pv" (v "k") (~~~0), st "mv" (v "k") 0]),
  "last" ::= (maxE 1 (DP.minE (v "m") (v "qhi")) - 1) >>> 6,
  "bot" ::= DP.minE ((v "last" + 1) <<< (6 : Expr)) (v "m"),
  "score" ::= v "bot",
  for_ "j" 0 (v "n") bandColumnStmt,
  if_ (v "score" ≤ᵤ v "kt") (block ["res" ::= v "score", "done" ::= 1]) ("kt" ::= v "kt" <<< 1)
]

def myersBandBody : Stmt := block [
  "res" ::= v "n",
  when (0 <ᵤ v "m") (block [
    "nb" ::= ((v "m" - 1) >>> 6) + 1,
    peqStmt,
    "diff" ::= sel (v "n" ≤ᵤ v "m") (v "m" - v "n") (v "n" - v "m"),
    "xlo" ::= sel (v "m" <ᵤ v "n") (v "n" - v "m") 0,
    "xhi" ::= sel (v "n" <ᵤ v "m") (v "m" - v "n") 0,
    "kt" ::= v "diff" + 64,
    "done" ::= 0,
    for_ "it" 0 64 (when (v "done" =ᵤ 0) bandRoundStmt)
  ])
]

def myersBand : Func :=
  fn "lhpc_myers_band"
    [arr "a" .u8, scalar "m" (.int .u64), arr "b" .u8, scalar "n" (.int .u64),
     arrMut "peq" .u64, arrMut "pv" .u64, arrMut "mv" .u64]
    (["res", "score", "nb", "last", "lb", "t", "i", "idx", "k", "j", "base", "hp", "hn",
      "pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp",
      "diff", "xlo", "xhi", "kt", "done", "it", "p", "qlo", "qhi", "jj", "fb", "bot", "botn"].map (·, .int .u64))
    myersBandBody (v "res") (.int .u64)

end LeanHPC.Kernels.Myers
