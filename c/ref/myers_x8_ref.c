/* Hand-written eight-lane Myers/Hyyro (baseline for lhpc_myers_x8).
 * Lane l aligns a[l*m .. l*m+m) with b[0..n); res[l] receives the distance.
 * Interleaved layout: word 8*(c*nb + k) + l of peq, word 8*k + l of pv/mv. */
#include <stdint.h>
#include <string.h>
#include "myers_ref.h"

void ref_myers_x8(const uint8_t *restrict a, uint64_t m, const uint8_t *restrict b, uint64_t n,
                  uint64_t *restrict peq, uint64_t *restrict pv, uint64_t *restrict mv, uint64_t *restrict res) {
  if (m == 0) {
    for (int l = 0; l < 8; l++) res[l] = n;
    return;
  }
  const uint64_t nb = ((m - 1) >> 6) + 1, sb = (m - 1) & 63;
  memset(peq, 0, 2048 * nb * sizeof *peq);
  for (uint64_t l = 0; l < 8; l++)
    for (uint64_t i = 0; i < m; i++) peq[8 * ((uint64_t)a[l * m + i] * nb + (i >> 6)) + l] |= UINT64_C(1) << (i & 63);
  for (uint64_t k = 0; k < 8 * nb; k++) { pv[k] = ~UINT64_C(0); mv[k] = 0; }
  uint64_t score[8];
  for (int l = 0; l < 8; l++) score[l] = m;
  for (uint64_t j = 0; j < n; j++) {
    const uint64_t *restrict pq = peq + 8 * (uint64_t)b[j] * nb;
    uint64_t hp[8], hn[8], ph[8], mh[8];
    for (int l = 0; l < 8; l++) { hp[l] = 1; hn[l] = 0; }
    for (uint64_t k = 0; k < nb; k++) {
      uint64_t *restrict pvk = pv + 8 * k, *restrict mvk = mv + 8 * k;
      const uint64_t *restrict eqk = pq + 8 * k;
      for (int l = 0; l < 8; l++) {
        uint64_t p = pvk[l], q = mvk[l], eq = eqk[l];
        uint64_t xv = eq | q;
        eq |= hn[l];
        uint64_t xh = (((eq & p) + p) ^ p) | eq;
        uint64_t h1 = q | ~(xh | p), h2 = p & xh;
        uint64_t php = (h1 << 1) | hp[l], mhp = (h2 << 1) | hn[l];
        pvk[l] = mhp | ~(xv | php);
        mvk[l] = php & xv;
        hp[l] = h1 >> 63; hn[l] = h2 >> 63; ph[l] = h1; mh[l] = h2;
      }
    }
    for (int l = 0; l < 8; l++) score[l] = score[l] + ((ph[l] >> sb) & 1) - ((mh[l] >> sb) & 1);
  }
  for (int l = 0; l < 8; l++) res[l] = score[l];
}
