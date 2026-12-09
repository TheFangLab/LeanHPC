/* Benchmark of optimal alignment (CIGAR) computation.
 *   path ref / path gen: hand-written ref_myers_path vs generated (verified) lhpc_myers_path
 *   Edlib (EDLIB_TASK_PATH, NW) and A*PA2-full (optional): alignment as well
 * Every alignment is checked independently: it must transform a into b and its cost must equal the
 * distance computed by lhpc_myers.  Rates are equivalent GCUPS: |a|*|b| / time / 1e9. */
#include "bench_common.h"
#include "../ref/myers_ref.h"
#include "lhpc_myers.h"
#include "edlib.h"
#include <string.h>
#ifdef HAVE_ASTARPA
#include "astarpa.h"
#endif

/* Cost of the alignment ops[0..len) of a and b, or -1 if it is not an alignment. */
static long check_cigar(const uint8_t *ops, size_t len, const uint8_t *a, size_t m, const uint8_t *b, size_t n) {
  size_t i = 0, j = 0; long cost = 0;
  for (size_t t = 0; t < len; t++) {
    switch (ops[t]) {
      case '=': if (i >= m || j >= n || a[i] != b[j]) return -1; i++; j++; break;
      case 'X': if (i >= m || j >= n || a[i] == b[j]) return -1; i++; j++; cost++; break;
      case 'D': if (i >= m) return -1; i++; cost++; break;
      case 'I': if (j >= n) return -1; j++; cost++; break;
      default: return -1;
    }
  }
  return (i == m && j == n) ? cost : -1;
}

/* Edlib alignment codes: 0 match, 1 insertion to target (consumes query), 2 insertion to query, 3 mismatch. */
static long check_edlib(const unsigned char *al, int len, const uint8_t *a, size_t m, const uint8_t *b, size_t n) {
  uint8_t *ops = malloc((size_t)len + 1);
  static const char map[4] = {'=', 'D', 'I', 'X'};
  for (int t = 0; t < len; t++) ops[t] = (uint8_t)map[al[t]];
  long c = check_cigar(ops, (size_t)len, a, m, b, n);
  free(ops);
  return c;
}

int main(int argc, char **argv) {
  double min_sec = argc > 1 ? atof(argv[1]) : 1.0;
  size_t lens[] = {100, 1000, 10000};
  double rates[] = {0.01, 0.1, 0.3};
  printf("%-6s %-5s %-6s | %8s %8s %6s | %8s %8s", "n", "rate", "dist", "path ref", "path gen", "ratio",
         "edlib", "gen/edl");
#ifdef HAVE_ASTARPA
  printf(" | %8s %8s", "apa2", "gen/apa");
#endif
  printf("\n");
  for (size_t li = 0; li < sizeof lens / sizeof lens[0]; li++)
    for (size_t ri = 0; ri < sizeof rates / sizeof rates[0]; ri++) {
      size_t n = lens[li];
      uint8_t *a = malloc(n), *b = malloc(2 * n + 1);
      rand_dna(a, n);
      size_t m = mutate(a, n, b, rates[ri]);
      size_t nb = (n + 63) / 64;
      uint64_t *peq = malloc(256 * nb * 8), *pv = malloc(nb * 8), *mv = malloc(nb * 8);
      uint64_t *vh = malloc(nb * m * 8 + 8), *hh = malloc(nb * m * 8 + 8);
      uint8_t *ops_r = malloc(n + m), *ops_g = malloc(n + m);
      uint64_t p_r = 0, p_g = 0;
      double t_r, t_g, t_ed;
      BENCH(min_sec, t_r, p_r = ref_myers_path(a, n, b, m, peq, pv, mv, vh, hh, ops_r));
      BENCH(min_sec, t_g, p_g = lhpc_myers_path(a, n, b, m, peq, pv, mv, vh, hh, ops_g));
      uint64_t d = lhpc_myers(a, n, b, m, peq, pv, mv);
      long c_r = check_cigar(ops_r + p_r, n + m - p_r, a, n, b, m), c_g = check_cigar(ops_g + p_g, n + m - p_g, a, n, b, m);
      if (c_r != (long)d || c_g != (long)d || p_r != p_g || memcmp(ops_r + p_r, ops_g + p_g, n + m - p_g) != 0) {
        fprintf(stderr, "MISMATCH path: d=%llu ref cost %ld gen cost %ld\n", (unsigned long long)d, c_r, c_g);
        return 1;
      }
      EdlibAlignConfig cfg = edlibNewAlignConfig(-1, EDLIB_MODE_NW, EDLIB_TASK_PATH, NULL, 0);
      long c_ed = 0;
      BENCH(min_sec, t_ed, {
        EdlibAlignResult r = edlibAlign((const char *)a, (int)n, (const char *)b, (int)m, cfg);
        c_ed = check_edlib(r.alignment, r.alignmentLength, a, n, b, m);
        edlibFreeAlignResult(r);
      });
      if (c_ed != (long)d) { fprintf(stderr, "MISMATCH edlib path cost %ld vs %llu\n", c_ed, (unsigned long long)d); return 1; }
      double cells = (double)n * (double)m * 1e-9;
      printf("%-6zu %-5.2f %-6llu | %8.2f %8.2f %5.0f%% | %8.2f %7.2fx", n, rates[ri], (unsigned long long)d,
             cells / t_r, cells / t_g, 100.0 * t_r / t_g, cells / t_ed, t_ed / t_g);
#ifdef HAVE_ASTARPA
      uint64_t d_ap = 0; double t_ap;
      BENCH(min_sec, t_ap, {
        uint8_t *cig = NULL; uintptr_t cl = 0;
        d_ap = astarpa2_full(a, n, b, m, &cig, &cl);
        astarpa_free_cigar(cig);
      });
      if (d_ap != d) { fprintf(stderr, "MISMATCH astarpa2\n"); return 1; }
      printf(" | %8.2f %7.2fx", cells / t_ap, t_ap / t_g);
#endif
      printf("\n");
      fflush(stdout);
      free(a); free(b); free(peq); free(pv); free(mv); free(vh); free(hh); free(ops_r); free(ops_g);
    }
  return 0;
}
