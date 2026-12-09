/* Hand-written Myers/Hyyro with traceback (baseline for lhpc_myers_path).
 * Forward pass records the Pv and Ph words of every block and column; the
 * traceback writes extended CIGAR bytes backwards into ops[p .. m+n) and returns p. */
#include <stdint.h>
#include <string.h>
#include "myers_ref.h"

uint64_t ref_myers_path(const uint8_t *restrict a, uint64_t m, const uint8_t *restrict b, uint64_t n,
                        uint64_t *restrict peq, uint64_t *restrict pv, uint64_t *restrict mv,
                        uint64_t *restrict vh, uint64_t *restrict hh, uint8_t *restrict ops) {
  uint64_t nb = 0;
  if (m > 0) {
    nb = ((m - 1) >> 6) + 1;
    memset(peq, 0, 256 * nb * sizeof *peq);
    for (uint64_t i = 0; i < m; i++) peq[(uint64_t)a[i] * nb + (i >> 6)] |= UINT64_C(1) << (i & 63);
    for (uint64_t k = 0; k < nb; k++) { pv[k] = ~UINT64_C(0); mv[k] = 0; }
    for (uint64_t j = 0; j < n; j++) {
      const uint64_t *pq = peq + (uint64_t)b[j] * nb;
      uint64_t *vj = vh + j * nb, *hj = hh + j * nb;
      uint64_t hp = 1, hn = 0;
      for (uint64_t k = 0; k < nb; k++) {
        uint64_t p = pv[k], q = mv[k], eq = pq[k];
        uint64_t xv = eq | q;
        eq |= hn;
        uint64_t xh = (((eq & p) + p) ^ p) | eq;
        uint64_t ph = q | ~(xh | p), mh = p & xh;
        uint64_t php = (ph << 1) | hp, mhp = (mh << 1) | hn;
        p = mhp | ~(xv | php);
        pv[k] = p; mv[k] = php & xv;
        vj[k] = p; hj[k] = ph;
        hp = ph >> 63; hn = mh >> 63;
      }
    }
  }
  uint64_t i = m, j = n, p = m + n;
  while (i + j > 0) {
    p--;
    if (i == 0) { ops[p] = 'I'; j--; continue; }
    if (j == 0) { ops[p] = 'D'; i--; continue; }
    uint64_t q = (j - 1) * nb + ((i - 1) >> 6), s = (i - 1) & 63;
    if (a[i - 1] == b[j - 1]) { ops[p] = '='; i--; j--; }
    else if ((vh[q] >> s) & 1) { ops[p] = 'D'; i--; }
    else if ((hh[q] >> s) & 1) { ops[p] = 'I'; j--; }
    else { ops[p] = 'X'; i--; j--; }
  }
  return p;
}
