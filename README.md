# LeanHPC

**LeanHPC** is a Lean 4 framework for authoring, formally verifying, and emitting low-level numeric, bit-parallel, and SIMD kernels as standalone, dependency-free C11 libraries.

Unlike verification pipelines that prove properties only of a high-level functional model or rely on an unverified C code extractor, LeanHPC proves **both functional correctness and the complete absence of undefined behavior on the generated C program itself**—against an operational C semantics at least as strict as ISO C11—while running at the speed of expert hand-tuned C and AVX2 intrinsics.

---

## Key Highlights

* **End-to-End Proofs Down to ISO C11 Semantics:** Every verified kernel connects a pure mathematical specification (e.g., `Spec.editDist`, proved equivalent to minimum-cost sequence alignment) to a deep-embedded imperative **Core IR**, lowers it through a **once-and-for-all verified compiler** (`Compiler.compileFunc_correct`) into **MiniC** (a Clight-shaped C11 subset modeling integer promotions, usual arithmetic conversions, and undefined behaviors as stuck states), and validates the emitted C text on every run via **parse-back translation validation** (`parseFunc (printFunc cf) = .ok cf`).
* **Total, Fuel-Free Program Logic & Guaranteed Zero UB:** Structured counted and early-exit IR loops give `exec : Stmt → State → Option State` a total, structurally recursive semantics with no fuel or step-indexing. Every source of C undefined behavior—out-of-bounds memory accesses, uninitialized reads, division by zero, over-wide shifts, `ctz(0)`/`clz(0)`, and signed integer-promotion overflow—maps to an explicit IR failure ruled out by the correctness proof.
* **Extensible 256-Bit SIMD via a Shared Operator Table:** Both Core IR and MiniC draw 256-bit vector semantics from a single unified operator table (`LeanHPC/Vec/Ops.lean`), making `compileVExpr_correct` parametric over vector instructions. Emitted SIMD code pairs with `leanhpc_intrinsics.h` to target **native AVX2**, **SIMDe** (e.g., ARM NEON on AArch64), or **portable C11** without modifying core compiler proofs.
* **Standalone, Dependency-Free C Output at Hand-Tuned Speed:** Emits clean, human-readable `.c` and `.h` files with `__restrict__`-qualified pointers, width-exact casts, no garbage collector, and zero runtime dependencies—achieving **98–137% (GCC)** and **93–131% (Clang)** of hand-written C throughput, and **96–110% (GCC)** of hand-written AVX2 intrinsics (up to **46 GB/s**).
* **Competitive with—and Often Faster than—Production Libraries:** On a single AMD EPYC core, the verified score-pruned Myers kernel (`lhpc_myers_prune`) outperforms the widely used **Edlib** C++ library on **10/12 benchmark points with GCC (up to 2.3×)** and **11/12 with Clang (up to 2.9×)**, while verified optimal alignment (`lhpc_myers_path`) runs **8.5–9.7× faster than Edlib** and **7.2–7.6× faster than A\*PA2** on short reads ($n = 100$).
* **Pure Lean 4 Core & Machine-Audited TCB:** Depends **only on Lean 4 core (zero Mathlib dependency)**. Every build runs an automated **Axiom Audit** (`LeanHPC/Audit.lean`) and escape-hatch scanner (`scripts/scan_escapes.py`), failing the build if any of the 54 headline theorems uses `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or any axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.

---

## Verification Pipeline

```text
Mathematical Spec     Spec.editDist : List α → List α → Nat  (proved = min-cost alignment)
   │  refinement      Algo.Myers.blockStep_correct, Spec.dpMat_succ_succ, …
Core IR Kernel        Kernels.Myers.myers : IR.Func          (deep embedding via Lean DSL)
   │  program logic   Kernels.Myers.myers_run                (returns editDist a b, no error)
   │  verified pass   Compiler.compileFunc_correct           (IR → MiniC, proved for all programs)
MiniC AST             Kernels.Myers.myers_C                  (terminates with editDist a b, no UB)
   │  parse-back      parseFunc (printFunc cf) = .ok cf      (validated on every C emission)
Standalone C11        generated/lhpc_myers.{c,h}
   │  C toolchain     gcc / clang + differential tests (ASan + UBSan across modes)
Machine Code
```

---

## Verified Kernels & Performance

All performance numbers report the **median of three full benchmark runs** on an AMD EPYC 7552 core (`taskset`-pinned, GCC 15.2 and Clang 21.1 with `-O3 -march=native`).

| Kernel | Emitted C Function | C-Level Correctness Theorem | Throughput & Baseline Comparison |
|---|---|---|---|
| Rolling-row Levenshtein DP | `lhpc_edit_dp` | `Kernels.DP.editDP_C` | **99–101%** (GCC), **97–99%** (Clang) of hand-written C |
| Myers/Hyyrö bit-parallel edit distance (multi-word) | `lhpc_myers` | `Kernels.Myers.myers_C` | **112–137%** (GCC), **116–131%** (Clang) of hand-written Edlib-style C; **17–19 GCUPS** |
| Banded Myers with Ukkonen band doubling | `lhpc_myers_band` | `Kernels.Myers.myersBand_C` | **98–101%** (GCC), **97–113%** (Clang) of hand-written banded C; up to **680 eq. GCUPS** |
| Banded Myers with score pruning & early exit | `lhpc_myers_prune` | `Kernels.Myers.myersPrune_C` | **98–104%** (GCC), **98–113%** (Clang) of hand-written pruned C; up to **1,080 eq. GCUPS**; beats **Edlib** on 10/12 (GCC) and 11/12 (Clang) points |
| 8-lane SIMD Myers (8 patterns × 1 text, auto-vectorized AVX2) | `lhpc_myers_x8` | `Kernels.Myers.myersX8_C` | **98–102%** (GCC), **93–100%** (Clang) of hand-written 8-lane C; **82–93 GCUPS** (4.5–5.2× eight scalar calls) |
| Optimal alignment & traceback (extended CIGAR: `=`, `X`, `D`, `I`) | `lhpc_myers_path` | `Kernels.Myers.myersPath_C` | **98–108%** (GCC), **98–104%** (Clang) of hand-written C; **8.5–9.7× Edlib** and **7.2–7.6× A\*PA2** at $n = 100$ |
| SIMD longest common prefix (32-byte `vcmpeq`/`vmovemask`, guarded `ctz64`) | `lhpc_lcp_simd` | `Kernels.SmokeSimd.lcp_C` | **96–110%** (GCC) of hand-written AVX2 intrinsics (**98–101%** on Clang for $n \ge 64\text{ KiB}$); up to **46 GB/s** (16× byte loop) |
| SIMD wavefront step (`vmax_i32` offsets, `vadds_u8` scores, `vhmax_u8`) | `lhpc_wfa_step` | `Kernels.SmokeSimd.wfa_C` | **2.2–3.1×** faster than a scalar loop |
| Basic & operator-coverage kernels (`sum`, `count_eq`, `axpy`, `mix`) | `lhpc_*` | `Compiler.compileFunc_correct` | Verified lowering + differential sanitizer test suites |

---

## Quick Start & Building

### Requirements
* **Lean 4** (`v4.37.0-rc2`, pinned in `lean-toolchain` and installed automatically via [`elan`](https://github.com/leanprover/elan))
* **C11 compiler**: `gcc` and/or `clang` (with `g++`/`clang++` only if running third-party C++ benchmarks)
* **Python 3**: used by `scripts/scan_escapes.py`

### Build & Verify Everything

```bash
git clone https://github.com/<your-org>/LeanHPC.git
cd LeanHPC

# 1. Build library, check all proofs, run axiom audit, and build the `lhpc` generator
lake build

# 2. Regenerate standalone C sources, headers, and differential test drivers
lake exe lhpc generated

# 3. Compile and run differential C tests (GCC/Clang, -O2/-O3, ASan+UBSan, all SIMD modes)
scripts/test_c.sh

# 4. Run full CI gate (proofs + axiom audit + escape-hatch scan + freshness diff + C tests)
scripts/ci.sh
```


---

## Using the Generated C Kernels

The files in `generated/` have **no external runtime dependencies**—simply compile or link the `.c` file alongside its `.h` header. All pointer preconditions documented in each header match the exact hypotheses of the corresponding `*_C` theorem.

### Edit Distance & Sequence Alignment (`lhpc_myers.h`, `lhpc_dp.h`)

```c
#include <stdint.h>
#include <stdlib.h>
#include "lhpc_myers.h"

/* nb = ceil(m / 64) 64-bit blocks; all workspaces must be pairwise disjoint and disjoint from a, b. */
uint64_t nb = (m + 63) / 64;
uint64_t *peq = malloc(256 * nb * sizeof(uint64_t));
uint64_t *pv  = malloc(nb * sizeof(uint64_t));
uint64_t *mv  = malloc(nb * sizeof(uint64_t));

/* Exact Myers/Hyyro bit-parallel edit distance (requires m + n < 2^60) */
uint64_t d_full = lhpc_myers(a, m, b, n, peq, pv, mv);

/* Ukkonen banded Myers (same signature & exact result; much faster on similar sequences) */
uint64_t d_band = lhpc_myers_band(a, m, b, n, peq, pv, mv);

/* Banded + score-pruned Myers (fastest on long sequences; requires 1 extra workspace `sc` of nb words) */
uint64_t *sc = malloc(nb * sizeof(uint64_t));
uint64_t d_prune = lhpc_myers_prune(a, m, b, n, peq, pv, mv, sc);

/* Eight patterns of equal length m (packed back-to-back in `a8`) aligned against `b` simultaneously */
uint64_t res[8], hv[32];
lhpc_myers_x8(a8, m, b, n, peq8 /* 2048*nb */, pv8 /* 8*nb */, mv8 /* 8*nb */, hv, res);

/* Optimal alignment traceback: ops[p .. m+n) stores '=', 'X', 'D' (consumes a), 'I' (consumes b) */
uint64_t *vh  = malloc(nb * n * sizeof(uint64_t)); /* requires nb * n < 2^60 */
uint64_t *hh  = malloc(nb * n * sizeof(uint64_t));
uint8_t  *ops = malloc(m + n);
uint64_t p = lhpc_myers_path(a, m, b, n, peq, pv, mv, vh, hh, ops);
```

### 256-Bit SIMD & Bit-Manipulation Kernels (`lhpc_simd.h`)

Kernels using 256-bit vectors or bit builtins include `leanhpc_intrinsics.h`, which supports three compile-time backends:
1. **Native AVX2 (x86-64):** compile with `-O3 -mavx2` (or `-march=native`).
2. **SIMDe (cross-architecture, including ARM NEON on AArch64):** compile with `-O3 -DLHPC_USE_SIMDE -I third_party/simde`.
3. **Portable C11 fallback:** compile with standard `-O3 -std=c11` (or force via `-DLHPC_FORCE_SCALAR`).

```c
#include "lhpc_simd.h"

/* Verified SIMD longest common prefix of a[0..n) and b[0..n) */
uint64_t lcp = lhpc_lcp_simd(a, b, n);

/* Verified SIMD wavefront step: updates 8 signed offsets and 32 saturating u8 scores */
uint32_t max_score = lhpc_wfa_step(om, oi, od, out, sc, pen);
```

---

## Authoring & Verifying a New Kernel

Kernels are first-class Lean 4 values of type `IR.Func`, written using the embedded DSL in `LeanHPC/IR/DSL.lean` (allowing ordinary Lean metaprogramming, specialization, and loop unrolling at generation time):

```lean
def sumU64 : Func := fn "lhpc_sum_u64" [arr "x" .u64, scalar "n" (.int .u64)]
  [("s", .int .u64), ("i", .int .u64)]
  (block [
    "s" ::= 0,
    for_ "i" 0 (v "n") ("s" ::= v "s" + ld "x" (v "i"))
  ])
  (v "s") (.int .u64)
```

To verify a kernel end-to-end at the C level:
1. **Prove IR correctness (`f_run`):** Use the symbolic execution and loop invariant rules in `LeanHPC/IR/Logic.lean` (`exec_for0` for counted loops, `exec_forCond` for early-exit loops, syntactic frame lemmas in `LeanHPC/IR/Frame.lean`, and SIMD lane lemmas in `LeanHPC/IR/VecLemmas.lean`).
2. **Lift to MiniC (`f_C`):** Apply `Compiler.compileFunc_correct` and discharge `Compiler.compileFunc f = some cf` automatically by `decide`.
3. **Register & Audit:** Add `#assert_axioms` entries in `LeanHPC/Audit.lean` and export the kernel in `Main.lean`.

---

## Trusted Computing Base (TCB)

To trust an emitted C function's guarantee, only the following minimal components are trusted:
* **Lean 4 Kernel (`v4.37.0-rc2`):** Machine-checked to use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **Problem Specifications (~45 lines in `LeanHPC/Spec/EditDistance.lean`):** Textbook definitions, with `editDist_isEditDistance` proving equivalence to minimum-cost alignment.
* **MiniC Operational Semantics & Re-Parser (`LeanHPC/C/`):** Models LP64 / x86-64 System V C11 integer promotions, arithmetic conversions, and non-aliasing `__restrict__` array blocks, treating all UB as stuck states. The pretty-printer itself is **untrusted**, as every emitted function is re-parsed and checked for AST equality at generation time.
* **Vector/Bit Builtin Table & Header (`LeanHPC/Vec/Ops.lean`, `leanhpc_intrinsics.h`):** Shared semantic definitions for `lhpc_*` builtins, cross-checked against all three C backend modes (AVX2, SIMDe, portable C11) via exhaustive operator probes.
* **Downstream C Compiler (`gcc` / `clang`):** Mitigated by automated differential testing against Lean's proved-equivalent fast interpreter (`IR.Fast.run_eq`) across `-O1`/`-O2`/`-O3` with `AddressSanitizer` and `UndefinedBehaviorSanitizer`.

