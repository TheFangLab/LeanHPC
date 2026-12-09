/* Benchmark of the eight-lane kernel: eight patterns of length m against one text b.
 *   x8 ref / x8 gen: hand-written ref_myers_x8 vs generated (verified) lhpc_myers_x8 (same algorithm)
 *   8x full / 8x prune: eight calls of the verified scalar kernels lhpc_myers / lhpc_myers_prune
 *   8x Edlib, 8x A*PA2 (optional): eight independent alignments
 * Rates are equivalent GCUPS over all eight pairs: 8*m*n / time / 1e9. */
#include "bench_common.h"
#include "../ref/myers_ref.h"
#include "lhpc_myers.h"
#include "edlib.h"
#include <string.h>
#ifdef HAVE_ASTARPA
#include "astarpa.h"
#endif

int main(int argc, char **argv) {
  double min_sec = argc > 1 ? atof(argv[1]) : 1.0;
  size_t lens[] = {100, 1000, 10000};
  double rates[] = {0.01, 0.1, 0.3};
  printf("%-6s %-5s | %8s %8s %6s | %8s %8s %8s %8s | %8s %8s %8s", "m", "rate", "x8 ref", "x8 gen", "ratio",
         "8x full", "speedup", "8x prune", "speedup", "8x edlib", "speedup", "mean d");
#ifdef HAVE_ASTARPA
  printf(" | %8s %8s", "8x apa2", "speedup");
#endif
  printf("\n");
  for (size_t li = 0; li < sizeof lens / sizeof lens[0]; li++)
    for (size_t ri = 0; ri < sizeof rates / sizeof rates[0]; ri++) {
      size_t m = lens[li], n = m, nb = (m + 63) / 64;
      uint8_t *a = malloc(8 * m), *b = malloc(n), *tmp = malloc(2 * m + 2);
      rand_dna(b, n);
      for (int l = 0; l < 8; l++) {   /* lane pattern: mutated copy of b, cut or padded to length m */
        size_t k = mutate(b, n, tmp, rates[ri]);
        if (k < m) rand_dna(tmp + k, m - k);
        memcpy(a + l * m, tmp, m);
      }
      uint64_t *peq = malloc(2048 * nb * 8), *pv = malloc(8 * nb * 8), *mv = malloc(8 * nb * 8), *sc = malloc(nb * 8);
      uint64_t hv[32], r_ref[8], r_gen[8], r_full[8], r_prn[8]; int r_ed[8];
      double t_ref, t_gen, t_full, t_prn, t_ed;
      BENCH(min_sec, t_ref, ref_myers_x8(a, m, b, n, peq, pv, mv, r_ref));
      BENCH(min_sec, t_gen, lhpc_myers_x8(a, m, b, n, peq, pv, mv, hv, r_gen));
      BENCH(min_sec, t_full, for (int l = 0; l < 8; l++) r_full[l] = lhpc_myers(a + l * m, m, b, n, peq, pv, mv));
      BENCH(min_sec, t_prn,
            for (int l = 0; l < 8; l++) r_prn[l] = lhpc_myers_prune(a + l * m, m, b, n, peq, pv, mv, sc));
      EdlibAlignConfig cfg = edlibNewAlignConfig(-1, EDLIB_MODE_NW, EDLIB_TASK_DISTANCE, NULL, 0);
      BENCH(min_sec, t_ed, for (int l = 0; l < 8; l++) {
        EdlibAlignResult r = edlibAlign((const char *)(a + l * m), (int)m, (const char *)b, (int)n, cfg);
        r_ed[l] = r.editDistance; edlibFreeAlignResult(r);
      });
      double dsum = 0;
      for (int l = 0; l < 8; l++) {
        if (r_gen[l] != r_ref[l] || r_gen[l] != r_full[l] || r_gen[l] != r_prn[l] || r_gen[l] != (uint64_t)r_ed[l]) {
          fprintf(stderr, "MISMATCH lane %d: gen %llu ref %llu full %llu prune %llu edlib %d\n", l,
                  (unsigned long long)r_gen[l], (unsigned long long)r_ref[l], (unsigned long long)r_full[l],
                  (unsigned long long)r_prn[l], r_ed[l]);
          return 1;
        }
        dsum += (double)r_gen[l];
      }
      double cells = 8.0 * (double)m * (double)n * 1e-9;
      printf("%-6zu %-5.2f | %8.2f %8.2f %5.0f%% | %8.2f %7.2fx %8.2f %7.2fx | %8.2f %7.2fx %8.1f", m, rates[ri],
             cells / t_ref, cells / t_gen, 100.0 * t_ref / t_gen, cells / t_full, t_full / t_gen, cells / t_prn,
             t_prn / t_gen, cells / t_ed, t_ed / t_gen, dsum / 8);
#ifdef HAVE_ASTARPA
      double t_ap;
      uint64_t d_ap[8];
      BENCH(min_sec, t_ap, for (int l = 0; l < 8; l++) {
        uint8_t *cig = NULL; uintptr_t cl = 0;
        d_ap[l] = astarpa2_full(a + l * m, m, b, n, &cig, &cl);
        astarpa_free_cigar(cig);
      });
      for (int l = 0; l < 8; l++)
        if (d_ap[l] != r_gen[l]) { fprintf(stderr, "MISMATCH astarpa2 lane %d\n", l); return 1; }
      printf(" | %8.2f %7.2fx", cells / t_ap, t_ap / t_gen);
#endif
      printf("\n");
      fflush(stdout);
      free(a); free(b); free(tmp); free(peq); free(pv); free(mv); free(sc);
    }
  return 0;
}
