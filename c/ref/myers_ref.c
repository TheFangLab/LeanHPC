/* Hand-written reference: Myers/Hyyro bit-parallel global edit distance,
 * full (unbanded) multi-block version in the style of Edlib's calculateBlock.
 * This is the baseline the generated lhpc_myers is compared against. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "myers_ref.h"

static inline int block(uint64_t *pv_io, uint64_t *mv_io, uint64_t eq, int hin, uint64_t *ph_out,
                        uint64_t *mh_out) {
  uint64_t pv = *pv_io, mv = *mv_io;
  uint64_t hneg = (uint64_t)(hin < 0);
  uint64_t xv = eq | mv;
  eq |= hneg;
  uint64_t xh = (((eq & pv) + pv) ^ pv) | eq;
  uint64_t ph = mv | ~(xh | pv);
  uint64_t mh = pv & xh;
  int hout = (int)(ph >> 63) - (int)(mh >> 63);
  *ph_out = ph;
  *mh_out = mh;
  ph = (ph << 1) | (uint64_t)(hin > 0);
  mh = (mh << 1) | hneg;
  *pv_io = mh | ~(xv | ph);
  *mv_io = ph & xv;
  return hout;
}

uint64_t ref_myers(const uint8_t *restrict a, size_t m, const uint8_t *restrict b, size_t n,
                   uint64_t *restrict peq, uint64_t *restrict pv, uint64_t *restrict mv) {
  if (m == 0) return n;
  size_t nb = (m + 63) / 64;
  unsigned lb = (unsigned)((m - 1) % 64);
  memset(peq, 0, 256 * nb * sizeof *peq);
  for (size_t i = 0; i < m; i++) peq[(size_t)a[i] * nb + i / 64] |= (uint64_t)1 << (i % 64);
  for (size_t k = 0; k < nb; k++) { pv[k] = ~(uint64_t)0; mv[k] = 0; }
  uint64_t score = m;
  for (size_t j = 0; j < n; j++) {
    const uint64_t *eqs = peq + (size_t)b[j] * nb;
    int h = 1;
    uint64_t ph = 0, mh = 0;
    for (size_t k = 0; k < nb; k++) h = block(&pv[k], &mv[k], eqs[k], h, &ph, &mh);
    score += ((ph >> lb) & 1) - ((mh >> lb) & 1);
  }
  return score;
}
