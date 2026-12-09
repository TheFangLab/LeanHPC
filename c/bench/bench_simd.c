/* Benchmark of the v2 SIMD smoke kernels against hand-written C.
 *
 * lcp:  lhpc_lcp_simd (verified: lcp_C) vs a scalar byte loop and, when AVX2 is
 *       available, the same block algorithm written by hand with intrinsics.
 *       Inputs are equal except for the last byte (the whole prefix is scanned).
 * wfa:  lhpc_wfa_step (verified: wfa_C) vs a scalar loop, applied to a stream of
 *       8-lane / 32-byte tiles.
 *
 * The baselines are noinline, so that every candidate is an out-of-line call, as the
 * generated function (compiled separately) is.
 * Times are the minimum over repeated samples (BENCH); for n < 65536 one sample is a batch
 * of 65536 / n calls, and the reported time is per call.
 *
 * The header mode of leanhpc_intrinsics.h (native AVX2, SIMDe, portable C) is
 * chosen at compile time; see scripts/bench.sh. */
#include "bench_common.h"
#include "lhpc_simd.h"
#include <string.h>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

__attribute__((noinline)) static uint64_t lcp_scalar(const uint8_t *a, const uint8_t *b, uint64_t n) {
  uint64_t i = 0;
  while (i < n && a[i] == b[i]) i++;
  return i;
}

#if defined(__AVX2__)
__attribute__((noinline)) static uint64_t lcp_avx2(const uint8_t *a, const uint8_t *b, uint64_t n) {
  uint64_t i = 0;
  for (; i + 32 <= n; i += 32) {
    __m256i x = _mm256_loadu_si256((const __m256i *)(a + i));
    __m256i y = _mm256_loadu_si256((const __m256i *)(b + i));
    uint32_t m = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, y));
    if (m != 0xFFFFFFFFu) return i + (uint64_t)__builtin_ctz(~m);
  }
  while (i < n && a[i] == b[i]) i++;
  return i;
}
#endif

__attribute__((noinline)) static uint32_t wfa_scalar(const uint32_t *om, const uint32_t *oi, const uint32_t *od, uint32_t *out,
                           uint8_t *sc, uint8_t pen) {
  for (int j = 0; j < 8; j++) {
    int32_t x = (int32_t)(om[j] + 1u), y = (int32_t)oi[j], z = (int32_t)od[j];
    int32_t m = x > y ? x : y;
    out[j] = (uint32_t)(m > z ? m : z);
  }
  uint32_t mx = 0;
  for (int j = 0; j < 32; j++) {
    unsigned s = (unsigned)sc[j] + pen;
    sc[j] = (uint8_t)(s > 255 ? 255 : s);
    if (sc[j] > mx) mx = sc[j];
  }
  return mx;
}

int main(int argc, char **argv) {
  double sec = argc > 1 ? atof(argv[1]) : 0.5;
#if defined(LHPC_USE_SIMDE)
  const char *mode = "SIMDe";
#elif defined(__AVX2__) && !defined(LHPC_FORCE_SCALAR)
  const char *mode = "native AVX2";
#else
  const char *mode = "portable C";
#endif
  printf("header mode: %s\n", mode);
  printf("%-6s %10s %12s %12s %12s %10s\n", "kernel", "n", "scalar GB/s", "hand GB/s", "lhpc GB/s",
         "lhpc/hand");
  static const uint64_t sizes[] = {64, 1000, 65536, 1u << 20, 16u << 20};
  for (size_t si = 0; si < sizeof sizes / sizeof sizes[0]; si++) {
    uint64_t n = sizes[si];
    uint8_t *a = malloc(n), *b = malloc(n);
    if (n == 0 || !a || !b) return 1;
    rand_dna(a, n);
    memcpy(b, a, n);
    b[n - 1] ^= 1;
    uint64_t r0 = lcp_scalar(a, b, n), r1 = lhpc_lcp_simd(a, b, n);
    if (r0 != n - 1 || r1 != n - 1) { printf("MISMATCH lcp n=%llu\n", (unsigned long long)n); return 1; }
    volatile uint64_t sink = 0;
    double ts, th = 0, tl;
    /* Small inputs take tens of nanoseconds, close to the timer's resolution and overhead,
     * so each timed sample runs `reps` calls; the empty asm with a memory clobber keeps the
     * compiler from merging or hoisting the calls. */
    const uint64_t reps = n >= 65536 ? 1 : 65536 / n;
#define LCP_REPS(call) for (uint64_t r_ = 0; r_ < reps; r_++) { __asm__ volatile("" ::: "memory"); sink += call; }
    BENCH(sec, ts, LCP_REPS(lcp_scalar(a, b, n)));
    BENCH(sec, tl, LCP_REPS(lhpc_lcp_simd(a, b, n)));
#if defined(__AVX2__)
    if (lcp_avx2(a, b, n) != n - 1) { printf("MISMATCH lcp_avx2\n"); return 1; }
    BENCH(sec, th, LCP_REPS(lcp_avx2(a, b, n)));
#endif
#undef LCP_REPS
    ts /= (double)reps; tl /= (double)reps; th /= (double)reps;
    double gb = (double)n / 1e9;
    if (th > 0)
      printf("%-6s %10llu %12.2f %12.2f %12.2f %9.1f%%\n", "lcp", (unsigned long long)n, gb / ts, gb / th,
             gb / tl, 100.0 * th / tl);
    else
      printf("%-6s %10llu %12.2f %12s %12.2f %10s\n", "lcp", (unsigned long long)n, gb / ts, "-", gb / tl, "-");
    free(a); free(b);
    (void)sink;
  }
  /* wfa: T tiles of (3 x 8 u32 + 32 u8) inputs */
  enum { T = 4096 };
  uint32_t *om = malloc(T * 8 * 4), *oi = malloc(T * 8 * 4), *od = malloc(T * 8 * 4);
  uint32_t *o1 = malloc(T * 8 * 4), *o2 = malloc(T * 8 * 4);
  uint8_t *s1 = malloc(T * 32), *s2 = malloc(T * 32);
  for (int i = 0; i < T * 8; i++) { om[i] = (uint32_t)rnd(); oi[i] = (uint32_t)rnd(); od[i] = (uint32_t)rnd(); }
  for (int i = 0; i < T * 32; i++) s1[i] = s2[i] = (uint8_t)rnd();
  for (int t = 0; t < T; t++) {
    uint32_t x = wfa_scalar(om + 8 * t, oi + 8 * t, od + 8 * t, o1 + 8 * t, s1 + 32 * t, 7);
    uint32_t y = lhpc_wfa_step(om + 8 * t, oi + 8 * t, od + 8 * t, o2 + 8 * t, s2 + 32 * t, 7);
    if (x != y || memcmp(o1 + 8 * t, o2 + 8 * t, 32) || memcmp(s1 + 32 * t, s2 + 32 * t, 32)) {
      printf("MISMATCH wfa tile %d\n", t); return 1;
    }
  }
  volatile uint32_t sink = 0;
  double ts, tl;
  BENCH(sec, ts, for (int t = 0; t < T; t++) sink += wfa_scalar(om + 8 * t, oi + 8 * t, od + 8 * t, o1 + 8 * t,
                                                                 s1 + 32 * t, 1));
  BENCH(sec, tl, for (int t = 0; t < T; t++) sink += lhpc_wfa_step(om + 8 * t, oi + 8 * t, od + 8 * t, o2 + 8 * t,
                                                                    s2 + 32 * t, 1));
  printf("%-6s %10s %9.2f ns/tile (scalar)  %9.2f ns/tile (lhpc)  speedup %.2fx\n", "wfa", "tiles",
         1e9 * ts / T, 1e9 * tl / T, ts / tl);
  (void)sink;
  free(om); free(oi); free(od); free(o1); free(o2); free(s1); free(s2);
  return 0;
}
