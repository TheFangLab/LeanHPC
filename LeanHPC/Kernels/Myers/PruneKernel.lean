/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Banded Myers with score-based pruning (Core IR)

```
uint64_t lhpc_myers_prune(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                          uint64_t *peq /* >= 256*nb */, uint64_t *pv /* >= nb */,
                          uint64_t *mv /* >= nb */, uint64_t *sc /* >= nb */)
```
Same contract and result as `lhpc_myers`.  Rounds with threshold `kt < 256`
are rounds of `lhpc_myers_band`.  Larger rounds keep a block range `fb … lb`
per column and the score at the bottom row of each block (`sc`); after each
column they

* grow the range by one block if the bottom cell of the previous column is
  relevant (`score + |offset| ≤ kt`),
* drop the last and/or the first block if a score test shows that it holds no
  relevant cell (`Algo.Myers.irrel_hi`, `irrel_lo`), and
* abandon the round (`ok = 0`) if no relevant cell is left
  (`Algo.Myers.no_rel_far`).
-/
import LeanHPC.Kernels.Myers.BandKernel

namespace LeanHPC.Kernels.Myers

open IR DSL

/-- `|x - y|` for unsigned `x`, `y`. -/
def absd (x y : Expr) : Expr := sel (y ≤ᵤ x) (x - y) (y - x)

/-- Lazy `x || y` on booleans (printed as `x ? x : y`). -/
def lor (x y : Expr) : Expr := sel x x y

/-- Lazy `x && y` on booleans (printed as `x ? y : x`). -/
def land (x y : Expr) : Expr := sel x y x

/-- Bottom row of block `q`: `min (64 (q+1)) m`. -/
def blkB (q : Expr) : Expr := DP.minE ((q + 1) <<< (6 : Expr)) (v "m")

/-- Score test: no relevant cell in rows `lo < i ≤ B` of column `jj`, given the score `s` at row `B`. -/
def irrelE (s B lo : Expr) : Expr :=
  lor (v "kt" + B + v "n" <ᵤ s + v "m" + v "jj")
    (v "kt" + B + v "m" + v "jj" <ᵤ s + (lo <<< (1 : Expr)) + 2 + v "n")

/-- Row 0 of column `jj` is not relevant. -/
def row0E : Expr := v "kt" + v "n" <ᵤ v "m" + (v "jj" <<< (1 : Expr))

/-- A full block, with the score update at its bottom row. -/
def pFullBlockStmt : Stmt := block [
  fullBlockStmt,
  st "sc" (v "k") ((ld "sc" (v "k") + v "hp") - v "hn")
]

/-- One column of a pruned round. -/
def pruneColumnStmt : Stmt := block [
  "jj" ::= v "j" + 1,
  "bl" ::= blkB (v "lb"),
  "s0" ::= ld "sc" (v "lb"),
  "o1" ::= (v "m" - v "bl") + v "j",
  "ext" ::= sel ((v "lb" + 1 <ᵤ v "nb") &&& (v "s0" + absd (v "o1") (v "n") ≤ᵤ v "kt")) 1 0,
  "base" ::= cast .u64 (ld "b" (v "j")) * v "nb",
  "hp" ::= 1,
  "hn" ::= 0,
  for_ "k" (v "fb") (v "lb") pFullBlockStmt,
  blockStmt (v "lb"),
  "sb" ::= (v "bl" - 1) - (v "lb" <<< (6 : Expr)),
  st "sc" (v "lb") ((ld "sc" (v "lb") + ((v "ph" >>> v "sb") &&& 1)) - ((v "mh" >>> v "sb") &&& 1)),
  "hp" ::= v "ph" >>> 63,
  "hn" ::= v "mh" >>> 63,
  when (v "ext" =ᵤ 1) (block [
    "lb" ::= v "lb" + 1,
    "bn" ::= blkB (v "lb"),
    st "pv" (v "lb") (~~~0),
    st "mv" (v "lb") 0,
    blockStmt (v "lb"),
    "sb" ::= (v "bn" - 1) - (v "lb" <<< (6 : Expr)),
    st "sc" (v "lb") (((v "s0" + (v "bn" - v "bl")) + ((v "ph" >>> v "sb") &&& 1)) - ((v "mh" >>> v "sb") &&& 1))
  ]),
  "bl" ::= blkB (v "lb"),
  when (land (v "fb" <ᵤ v "lb") (irrelE (ld "sc" (v "lb")) (v "bl") (v "lb" <<< (6 : Expr)))) ("lb" ::= v "lb" - 1),
  when (land (land (v "fb" <ᵤ v "lb") (irrelE (ld "sc" (v "fb")) ((v "fb" + 1) <<< (6 : Expr)) (v "fb" <<< (6 : Expr))))
      (lor (0 <ᵤ v "fb") row0E)) ("fb" ::= v "fb" + 1),
  when (land (land (v "fb" =ᵤ v "lb") (irrelE (ld "sc" (v "fb")) (blkB (v "fb")) (v "fb" <<< (6 : Expr))))
      (lor (0 <ᵤ v "fb") row0E)) ("ok" ::= 0)
]

/-- One pruned round with threshold `kt`. -/
def pruneRoundStmt : Stmt := block [
  "p" ::= (v "kt" - v "diff") >>> 1,
  "qhi" ::= v "p" + v "xhi",
  "lb" ::= (maxE 1 (DP.minE (v "m") (v "qhi")) - 1) >>> 6,
  "fb" ::= 0,
  for_ "k" 0 (v "lb" + 1) (block [st "pv" (v "k") (~~~0), st "mv" (v "k") 0, st "sc" (v "k") (blkB (v "k"))]),
  "ok" ::= 1,
  for_ "j" 0 (v "n") (when (v "ok" =ᵤ 1) pruneColumnStmt),
  if_ (v "ok" =ᵤ 1)
    (if_ ((v "lb" + 1 =ᵤ v "nb") &&& (ld "sc" (v "lb") ≤ᵤ v "kt"))
      (block ["res" ::= ld "sc" (v "lb"), "done" ::= 1])
      ("kt" ::= v "kt" <<< 1))
    ("kt" ::= v "kt" <<< 1)
]

def myersPruneBody : Stmt := block [
  "res" ::= v "n",
  when (0 <ᵤ v "m") (block [
    "nb" ::= ((v "m" - 1) >>> 6) + 1,
    peqStmt,
    "diff" ::= sel (v "n" ≤ᵤ v "m") (v "m" - v "n") (v "n" - v "m"),
    "xlo" ::= sel (v "m" <ᵤ v "n") (v "n" - v "m") 0,
    "xhi" ::= sel (v "n" <ᵤ v "m") (v "m" - v "n") 0,
    "kt" ::= v "diff" + 64,
    "done" ::= 0,
    for_ "it" 0 64 (when (v "done" =ᵤ 0) (if_ (v "kt" <ᵤ 256) bandRoundStmt pruneRoundStmt))
  ])
]

def myersPrune : Func :=
  fn "lhpc_myers_prune"
    [arr "a" .u8, scalar "m" (.int .u64), arr "b" .u8, scalar "n" (.int .u64),
     arrMut "peq" .u64, arrMut "pv" .u64, arrMut "mv" .u64, arrMut "sc" .u64]
    (["res", "score", "nb", "last", "lb", "t", "i", "idx", "k", "j", "base", "hp", "hn",
      "pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp",
      "diff", "xlo", "xhi", "kt", "done", "it", "p", "qlo", "qhi", "jj", "fb", "bot", "botn",
      "ok", "bl", "s0", "o1", "ext", "sb", "bn"].map (·, .int .u64))
    myersPruneBody (v "res") (.int .u64)

end LeanHPC.Kernels.Myers
