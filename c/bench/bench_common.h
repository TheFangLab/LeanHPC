#ifndef LHPC_BENCH_COMMON_H
#define LHPC_BENCH_COMMON_H
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static inline double now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static uint64_t bench_rng = 0x9E3779B97F4A7C15ull;
static inline uint64_t rnd(void) {
  bench_rng ^= bench_rng >> 12; bench_rng ^= bench_rng << 25; bench_rng ^= bench_rng >> 27;
  return bench_rng * 0x2545F4914F6CDD1Dull;
}

/* Random DNA sequence. */
static inline void rand_dna(uint8_t *s, size_t n) {
  static const char alpha[4] = {'A', 'C', 'G', 'T'};
  for (size_t i = 0; i < n; i++) s[i] = (uint8_t)alpha[rnd() & 3];
}

/* Copy of `src` with a fraction `rate` of positions mutated (substitution,
 * insertion or deletion).  Returns the length of the result. */
static inline size_t mutate(const uint8_t *src, size_t n, uint8_t *dst, double rate) {
  static const char alpha[4] = {'A', 'C', 'G', 'T'};
  size_t k = 0;
  for (size_t i = 0; i < n; i++) {
    double u = (double)(rnd() >> 11) / 9007199254740992.0;
    if (u < rate / 3) { dst[k++] = (uint8_t)alpha[rnd() & 3]; }          /* substitution */
    else if (u < 2 * rate / 3) { dst[k++] = (uint8_t)alpha[rnd() & 3]; dst[k++] = src[i]; } /* insertion */
    else if (u < rate) { }                                               /* deletion */
    else dst[k++] = src[i];
  }
  return k;
}

/* Run `body` repeatedly for at least `min_sec`, return best seconds per run. */
#define BENCH(min_sec, best, body)                                    \
  do {                                                                \
    double t_start_ = now_sec(); best = 1e30; int reps_ = 0;         \
    while (now_sec() - t_start_ < (min_sec) || reps_ < 3) {           \
      double t0_ = now_sec(); body; double t1_ = now_sec();          \
      if (t1_ - t0_ < best) { best = t1_ - t0_; } reps_++;           \
    }                                                                 \
  } while (0)

#endif
