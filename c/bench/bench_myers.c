/* Benchmark of the Myers kernels.
 *   full: generated (verified) lhpc_myers vs hand-written ref_myers (same algorithm)
 *   band: generated lhpc_myers_band vs hand-written ref_myers_band (same algorithm)
 *   prune: generated lhpc_myers_prune vs hand-written ref_myers_prune (same algorithm)
 *   Edlib (banded Myers, Ukkonen doubling, score-based band pruning, NW mode)
 *   A*PA2-full (optional, -DHAVE_ASTARPA; also computes a CIGAR)
 * All rates are equivalent GCUPS: |a|*|b| / time / 1e9. */
#include "bench_common.h"
#include "../ref/myers_ref.h"
#include "../ref/edit_ref.h"
#include "lhpc_myers.h"
#include "edlib.h"
#ifdef HAVE_ASTARPA
#include "astarpa.h"
#endif

static int check(const char *what, uint64_t got, uint64_t want) {
  if (got == want) return 0;
  fprintf(stderr, "MISMATCH %s: %llu, expected %llu\n", what, (unsigned long long)got, (unsigned long long)want);
  return 1;
}

int main(int argc, char **argv) {
  double min_sec = argc > 1 ? atof(argv[1]) : 1.0;
  size_t lens[] = {100, 1000, 10000, 100000};
  double rates[] = {0.01, 0.1, 0.3};
  printf("%-7s %-5s %-6s | %8s %8s %6s | %8s %8s %6s | %8s %8s %6s | %8s %8s", "n", "rate", "dist", "full ref",
         "full gen", "ratio", "band ref", "band gen", "ratio", "prn ref", "prn gen", "ratio", "edlib", "gen/edl");
#ifdef HAVE_ASTARPA
  printf(" %8s %8s", "apa2", "gen/apa");
#endif
  printf("\n");
  for (size_t li = 0; li < sizeof lens / sizeof lens[0]; li++)
    for (size_t ri = 0; ri < sizeof rates / sizeof rates[0]; ri++) {
      size_t n = lens[li];
      uint8_t *a = malloc(n), *b = malloc(2 * n + 1);
      rand_dna(a, n);
      size_t m = mutate(a, n, b, rates[ri]);
      size_t nb = (n + 63) / 64;
      uint64_t *peq = malloc(256 * nb * 8), *pv = malloc(nb * 8), *mv = malloc(nb * 8), *sc = malloc(nb * 8);
      uint64_t d_rf = 0, d_gf = 0, d_rb = 0, d_gb = 0, d_rp = 0, d_gp = 0; int d_ed = 0;
      double t_rf, t_gf, t_rb, t_gb, t_rp, t_gp, t_ed;
      BENCH(min_sec, t_rf, d_rf = ref_myers(a, n, b, m, peq, pv, mv));
      BENCH(min_sec, t_gf, d_gf = lhpc_myers(a, n, b, m, peq, pv, mv));
      BENCH(min_sec, t_rb, d_rb = ref_myers_band(a, n, b, m, peq, pv, mv));
      BENCH(min_sec, t_gb, d_gb = lhpc_myers_band(a, n, b, m, peq, pv, mv));
      BENCH(min_sec, t_rp, d_rp = ref_myers_prune(a, n, b, m, peq, pv, mv, sc));
      BENCH(min_sec, t_gp, d_gp = lhpc_myers_prune(a, n, b, m, peq, pv, mv, sc));
      EdlibAlignConfig cfg = edlibNewAlignConfig(-1, EDLIB_MODE_NW, EDLIB_TASK_DISTANCE, NULL, 0);
      BENCH(min_sec, t_ed, {
        EdlibAlignResult r = edlibAlign((const char *)a, (int)n, (const char *)b, (int)m, cfg);
        d_ed = r.editDistance; edlibFreeAlignResult(r);
      });
      if (n <= 10000) {
        uint64_t *row = malloc((n + 1) * 8);
        uint64_t d0 = ref_edit_dp(a, n, b, m, row);
        free(row);
        if (check("full DP vs ref_myers", d_rf, d0)) return 1;
      }
      if (check("lhpc_myers", d_gf, d_rf) || check("ref_myers_band", d_rb, d_rf) ||
          check("lhpc_myers_band", d_gb, d_rf) || check("ref_myers_prune", d_rp, d_rf) ||
          check("lhpc_myers_prune", d_gp, d_rf) || check("edlib", (uint64_t)d_ed, d_rf))
        return 1;
      double cells = (double)n * (double)m * 1e-9;
      printf("%-7zu %-5.2f %-6llu | %8.2f %8.2f %5.0f%% | %8.2f %8.2f %5.0f%% | %8.2f %8.2f %5.0f%% | %8.2f %7.2fx",
             n, rates[ri], (unsigned long long)d_rf, cells / t_rf, cells / t_gf, 100.0 * t_rf / t_gf, cells / t_rb,
             cells / t_gb, 100.0 * t_rb / t_gb, cells / t_rp, cells / t_gp, 100.0 * t_rp / t_gp, cells / t_ed,
             t_ed / t_gp);
#ifdef HAVE_ASTARPA
      uint64_t d_ap = 0; double t_ap;
      BENCH(min_sec, t_ap, {
        uint8_t *cig = NULL; uintptr_t cl = 0;
        d_ap = astarpa2_full(a, n, b, m, &cig, &cl);
        astarpa_free_cigar(cig);
      });
      if (check("astarpa2", d_ap, d_rf)) return 1;
      printf(" %8.2f %7.2fx", cells / t_ap, t_ap / t_gp);
#endif
      printf("\n");
      fflush(stdout);
      free(a); free(b); free(peq); free(pv); free(mv); free(sc);
    }
  return 0;
}
