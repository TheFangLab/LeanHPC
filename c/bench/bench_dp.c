/* Benchmark: generated (verified) lhpc_edit_dp vs hand-written ref_edit_dp. */
#include "bench_common.h"
#include "../ref/edit_ref.h"
#include "lhpc_dp.h"

int main(int argc, char **argv) {
  double min_sec = argc > 1 ? atof(argv[1]) : 1.0;
  size_t lens[] = {100, 1000, 10000};
  printf("%-8s %-8s %12s %12s %8s\n", "n", "dist", "ref GCUPS", "lhpc GCUPS", "ratio");
  for (size_t li = 0; li < sizeof lens / sizeof lens[0]; li++) {
    size_t n = lens[li];
    uint8_t *a = malloc(n), *b = malloc(2 * n + 1);
    uint64_t *row = malloc((n + 1) * sizeof *row);
    rand_dna(a, n);
    size_t m = mutate(a, n, b, 0.1);
    uint64_t d1 = 0, d2 = 0;
    double t_ref, t_gen;
    BENCH(min_sec, t_ref, d1 = ref_edit_dp(a, n, b, m, row));
    BENCH(min_sec, t_gen, d2 = lhpc_edit_dp(a, n, b, m, row));
    if (d1 != d2) { fprintf(stderr, "MISMATCH %llu %llu\n", (unsigned long long)d1, (unsigned long long)d2); return 1; }
    double cells = (double)n * (double)m;
    printf("%-8zu %-8llu %12.3f %12.3f %7.1f%%\n", n, (unsigned long long)d1, cells / t_ref * 1e-9,
           cells / t_gen * 1e-9, 100.0 * t_ref / t_gen);
    free(a); free(b); free(row);
  }
  return 0;
}
