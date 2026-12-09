/* Hand-written banded Myers/Hyyro edit distance with Ukkonen band doubling.
 * Reference (and prototype) for the verified kernel lhpc_myers_band.
 *
 * For a threshold k >= |m - n| the computed region of column j is the block
 * range [fb(j), lb(j)] covering the rows i with |i - j| + |(m - n) - (i - j)| <= k.
 * Cells above the region take horizontal delta +1 (hin = +1 for the first
 * block), cells below take vertical delta +1 (fresh blocks are pv = ~0).
 * The result is an upper bound of the edit distance, exact when it is <= k. */
#include "myers_ref.h"

static inline uint64_t umin(uint64_t x, uint64_t y) { return x < y ? x : y; }
static inline uint64_t umax(uint64_t x, uint64_t y) { return x > y ? x : y; }

uint64_t ref_myers_band(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                        uint64_t *peq, uint64_t *pv, uint64_t *mv) {
  if (m == 0) return n;
  uint64_t nb = ((m - 1) >> 6) + 1;
  for (uint64_t t = 0; t < nb * 256; t++) peq[t] = 0;
  for (uint64_t i = 0; i < m; i++) peq[(uint64_t)a[i] * nb + (i >> 6)] |= UINT64_C(1) << (i & 63);
  uint64_t diff = m >= n ? m - n : n - m;
  uint64_t xlo = n > m ? n - m : 0, xhi = m > n ? m - n : 0;
  uint64_t k = diff + 64;
  for (;;) {
    uint64_t p = (k - diff) >> 1, qlo = p + xlo, qhi = p + xhi;
    for (uint64_t q = 0; q < nb; q++) { pv[q] = ~UINT64_C(0); mv[q] = 0; }
    uint64_t lbk = (umax(1, umin(m, qhi)) - 1) >> 6;
    uint64_t bot = umin(64 * (lbk + 1), m);
    uint64_t score = bot;
    for (uint64_t j = 0; j < n; j++) {
      uint64_t jj = j + 1;
      uint64_t fbn = (umax(1, jj > qlo ? jj - qlo : 0) - 1) >> 6;
      uint64_t lbn = (umin(m, jj + qhi) - 1) >> 6;
      uint64_t botn = umin(64 * (lbn + 1), m);
      score += botn - bot;
      bot = botn;
      const uint64_t *pq = peq + (uint64_t)b[j] * nb;
      uint64_t hp = 1, hn = 0, ph = 0, mh = 0;
      for (uint64_t q = fbn; q <= lbn; q++) {
        uint64_t pvk = pv[q], mvk = mv[q], eq = pq[q];
        uint64_t xv = eq | mvk;
        eq |= hn;
        uint64_t xh = (((eq & pvk) + pvk) ^ pvk) | eq;
        ph = mvk | ~(xh | pvk);
        mh = pvk & xh;
        uint64_t php = (ph << 1) | hp, mhp = (mh << 1) | hn;
        pv[q] = mhp | ~(xv | php);
        mv[q] = php & xv;
        hp = ph >> 63; hn = mh >> 63;
      }
      uint64_t sbit = botn - 1 - 64 * lbn;
      score = score + ((ph >> sbit) & 1) - ((mh >> sbit) & 1);
    }
    if (score <= k) return score;
    k *= 2;
  }
}
