/-
Copyright (c) 2026 Lean-HPC contributors. Released under Apache 2.0 license.

# Myers with traceback: an optimal alignment (Core IR)

```
uint64_t lhpc_myers_path(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                         uint64_t *peq /* >= 256*nb */, uint64_t *pv /* >= nb */, uint64_t *mv /* >= nb */,
                         uint64_t *vh /* >= nb*n */, uint64_t *hh /* >= nb*n */, uint8_t *ops /* >= m+n */)
```
Returns `p`; afterwards `ops[p .. m+n)` is an optimal alignment of `a` and `b`
in extended CIGAR codes, one byte per operation: `'='` match, `'X'`
substitution, `'D'` deletion (consumes `a`), `'I'` insertion (consumes `b`).

The forward pass is `lhpc_myers` that also records, for every column `j` and
block `k`, the new vertical delta word `Pv` (`vh[j nb + k]`) and the horizontal
delta word `Ph` (`hh[j nb + k]`).  The traceback walks from `(m, n)` to `(0, 0)`
and writes the operations backwards; at a cell `(i, j)` it takes

* a match if `a[i-1] = b[j-1]` (then `D(i-1, j-1) = D(i, j)`),
* otherwise a deletion if `D(i-1, j) = D(i, j) - 1` (bit of `vh`),
* otherwise an insertion if `D(i, j-1) = D(i, j) - 1` (bit of `hh`),
* otherwise a substitution (then `D(i-1, j-1) = D(i, j) - 1`).

Every step lowers `i + j` by one or two, so the first `⌈(m+n)/2⌉` steps are
all active and need no test; the remaining (at most `⌊(m+n)/2⌋`) steps run
in a guarded loop.  For mostly diagonal paths that loop is (almost) empty.
-/
import LeanHPC.Kernels.Myers.Kernel

namespace LeanHPC.Kernels.Myers

open IR DSL

/-- A full block, recording its outputs. -/
def pathBlockStmt : Stmt := block [
  fullBlockStmt,
  st "vh" (v "hb" + v "k") (ld "pv" (v "k")),
  st "hh" (v "hb" + v "k") (v "ph")
]

/-- Column step for character `b[j]`, recording the column. -/
def pathColumnStmt : Stmt := block [
  "base" ::= cast .u64 (ld "b" (v "j")) * v "nb",
  "hb" ::= v "j" * v "nb",
  "hp" ::= 1,
  "hn" ::= 0,
  for_ "k" 0 (v "last") pathBlockStmt,
  blockStmt (v "last"),
  scoreStmt,
  st "vh" (v "hb" + v "last") (ld "pv" (v "last")),
  st "hh" (v "hb" + v "last") (v "ph")
]

/-- One traceback step from cell `(i, j)` (requires `i + j > 0`). -/
def tbStmt : Stmt := block [
  "p" ::= v "p" - (1 : Expr),
  if_ (v "i" =ᵤ 0) (block [st "ops" (v "p") (u8 73), "j" ::= v "j" - 1])
    (if_ (v "j" =ᵤ 0) (block [st "ops" (v "p") (u8 68), "i" ::= v "i" - 1])
      (block [
        "q" ::= (v "j" - (1 : Expr)) * v "nb" + ((v "i" - (1 : Expr)) >>> (6 : Expr)),
        "sb" ::= (v "i" - (1 : Expr)) &&& (63 : Expr),
        if_ (ld "a" (v "i" - 1) =ᵤ ld "b" (v "j" - 1))
          (block [st "ops" (v "p") (u8 61), "i" ::= v "i" - 1, "j" ::= v "j" - 1])
          (if_ (((ld "vh" (v "q") >>> v "sb") &&& 1) =ᵤ 1)
            (block [st "ops" (v "p") (u8 68), "i" ::= v "i" - 1])
            (if_ (((ld "hh" (v "q") >>> v "sb") &&& 1) =ᵤ 1)
              (block [st "ops" (v "p") (u8 73), "j" ::= v "j" - 1])
              (block [st "ops" (v "p") (u8 88), "i" ::= v "i" - 1, "j" ::= v "j" - 1])))]))
]

def myersPathBody : Stmt := block [
  "p" ::= v "m" + v "n",
  "nb" ::= 0,
  when (0 <ᵤ v "m") (block [
    "nb" ::= ((v "m" - 1) >>> 6) + 1,
    "last" ::= v "nb" - 1,
    "lb" ::= (v "m" - 1) &&& 63,
    peqStmt,
    for_ "k" 0 (v "nb") (block [st "pv" (v "k") (~~~0), st "mv" (v "k") 0]),
    "score" ::= v "m",
    for_ "j" 0 (v "n") pathColumnStmt
  ]),
  "i" ::= v "m",
  "j" ::= v "n",
  "len" ::= (v "i" + v "j" + 1) >>> (1 : Expr),
  for_ "s" 0 (v "len") tbStmt,
  "len" ::= v "i" + v "j",
  for_ "s" 0 (v "len") (when (0 <ᵤ v "i" + v "j") tbStmt)
]

def myersPath : Func :=
  fn "lhpc_myers_path"
    [arr "a" .u8, scalar "m" (.int .u64), arr "b" .u8, scalar "n" (.int .u64),
     arrMut "peq" .u64, arrMut "pv" .u64, arrMut "mv" .u64, arrMut "vh" .u64, arrMut "hh" .u64,
     arrMut "ops" .u8]
    (["score", "nb", "last", "lb", "t", "i", "idx", "k", "j", "base", "hb", "hp", "hn",
      "pvk", "mvk", "eq", "xv", "xh", "ph", "mh", "php", "mhp", "p", "s", "q", "sb", "len"].map (·, .int .u64))
    myersPathBody (v "p") (.int .u64)

end LeanHPC.Kernels.Myers
