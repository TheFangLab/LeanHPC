/* Hand-written banded Myers/Hyyro edit distance with score-based pruning.
 * Reference (and prototype) for the verified kernel lhpc_myers_prune.
 *
 * Rounds with threshold k < 256 are rounds of ref_myers_band.  Larger rounds
 * keep a block range [fb, lb] per column and the score at the bottom row of
 * each block (sc).  A cell (i, j) is relevant if D(i, j) + |(m - i) - (n - j)| <= k.
 * After each column the range grows by one block if the bottom cell of the
 * previous column is relevant, the last and the first block are dropped if
 * their score shows that they hold no relevant cell, and the round stops
 * when no relevant cell is left. */
#include "myers_ref.h"

static inline uint64_t umin(uint64_t x, uint64_t y) { return x < y ? x : y; }
static inline uint64_t umax(uint64_t x, uint64_t y) { return x > y ? x : y; }

#define STEP(PVK, MVK, EQ, HP, HN, PH, MH, PVO, MVO) do { \
    uint64_t xv_ = (EQ) | (MVK), eq_ = (EQ) | (HN); \
    uint64_t xh_ = (((eq_ & (PVK)) + (PVK)) ^ (PVK)) | eq_; \
    PH = (MVK) | ~(xh_ | (PVK)); MH = (PVK) & xh_; \
    uint64_t php_ = (PH << 1) | (HP), mhp_ = (MH << 1) | (HN); \
    PVO = mhp_ | ~(xv_ | php_); MVO = php_ & xv_; } while (0)

/* No relevant cell in rows lo < i <= B of column jj, given the score s at row B. */
static inline int irrel(uint64_t s, uint64_t B, uint64_t lo, uint64_t m, uint64_t n, uint64_t jj, uint64_t k) {
  return (k + B + n < s + m + jj) | (k + B + m + jj < s + 2 * lo + 2 + n);
}

uint64_t ref_myers_prune(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                         uint64_t *peq, uint64_t *pv, uint64_t *mv, uint64_t *sc) {
  if (m == 0) return n;
  uint64_t nb = ((m - 1) >> 6) + 1;
  for (uint64_t t = 0; t < nb * 256; t++) peq[t] = 0;
  for (uint64_t i = 0; i < m; i++) peq[(uint64_t)a[i] * nb + (i >> 6)] |= UINT64_C(1) << (i & 63);
  uint64_t diff = m >= n ? m - n : n - m;
  uint64_t xlo = n > m ? n - m : 0, xhi = m > n ? m - n : 0;
  uint64_t k = diff + 64;
  for (;;) {
    uint64_t p = (k - diff) >> 1, qhi = p + xhi;
    if (k < 256) { /* a banded round */
      uint64_t qlo = p + xlo;
      for (uint64_t q = 0; q < nb; q++) { pv[q] = ~UINT64_C(0); mv[q] = 0; }
      uint64_t lbk = (umax(1, umin(m, qhi)) - 1) >> 6, bot = umin(64 * (lbk + 1), m), score = bot;
      for (uint64_t j = 0; j < n; j++) {
        uint64_t jj = j + 1;
        uint64_t fbn = (umax(1, jj > qlo ? jj - qlo : 0) - 1) >> 6, lbn = (umin(m, jj + qhi) - 1) >> 6;
        uint64_t botn = umin(64 * (lbn + 1), m);
        score += botn - bot; bot = botn;
        const uint64_t *pq = peq + (uint64_t)b[j] * nb;
        uint64_t hp = 1, hn = 0, ph = 0, mh = 0;
        for (uint64_t q = fbn; q <= lbn; q++) {
          STEP(pv[q], mv[q], pq[q], hp, hn, ph, mh, pv[q], mv[q]);
          hp = ph >> 63; hn = mh >> 63;
        }
        uint64_t sbit = botn - 1 - 64 * lbn;
        score = score + ((ph >> sbit) & 1) - ((mh >> sbit) & 1);
      }
      if (score <= k) return score;
      k *= 2;
      continue;
    }
    /* a pruned round */
    uint64_t lb = (umax(1, umin(m, qhi)) - 1) >> 6, fb = 0;
    for (uint64_t q = 0; q <= lb; q++) { pv[q] = ~UINT64_C(0); mv[q] = 0; sc[q] = umin(64 * (q + 1), m); }
    uint64_t ok = 1;
    for (uint64_t j = 0; j < n && ok; j++) {
      uint64_t jj = j + 1;
      uint64_t bl = umin(64 * (lb + 1), m);
      uint64_t s0 = sc[lb], o1 = m - bl + j;
      uint64_t ext = (lb + 1 < nb) & (s0 + (o1 >= n ? o1 - n : n - o1) <= k);
      const uint64_t *pq = peq + (uint64_t)b[j] * nb;
      uint64_t hp = 1, hn = 0, ph, mh;
      for (uint64_t q = fb; q < lb; q++) { /* full blocks */
        STEP(pv[q], mv[q], pq[q], hp, hn, ph, mh, pv[q], mv[q]);
        hp = ph >> 63; hn = mh >> 63;
        sc[q] = sc[q] + hp - hn;
      }
      { /* the last block */
        uint64_t sb = bl - 1 - 64 * lb;
        STEP(pv[lb], mv[lb], pq[lb], hp, hn, ph, mh, pv[lb], mv[lb]);
        sc[lb] = sc[lb] + ((ph >> sb) & 1) - ((mh >> sb) & 1);
        hp = ph >> 63; hn = mh >> 63;
      }
      if (ext) { /* one more block below */
        lb++;
        uint64_t bn = umin(64 * (lb + 1), m), sb = bn - 1 - 64 * lb;
        STEP(~UINT64_C(0), UINT64_C(0), pq[lb], hp, hn, ph, mh, pv[lb], mv[lb]);
        sc[lb] = s0 + (bn - bl) + ((ph >> sb) & 1) - ((mh >> sb) & 1);
      }
      bl = umin(64 * (lb + 1), m);
      if (fb < lb && irrel(sc[lb], bl, 64 * lb, m, n, jj, k)) lb--;
      uint64_t row0 = k + n < m + 2 * jj;
      if (fb < lb && irrel(sc[fb], 64 * (fb + 1), 64 * fb, m, n, jj, k) && (fb > 0 || row0)) fb++;
      if (fb == lb && irrel(sc[fb], umin(64 * (fb + 1), m), 64 * fb, m, n, jj, k) && (fb > 0 || row0)) ok = 0;
    }
    if (ok && lb + 1 == nb && sc[lb] <= k) return sc[lb];
    k *= 2;
  }
}
