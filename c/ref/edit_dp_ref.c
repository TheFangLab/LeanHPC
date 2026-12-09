/* Hand-written reference: rolling-row Levenshtein DP (the baseline the
 * generated lhpc_edit_dp is compared against).  Idiomatic C, same algorithm. */
#include <stddef.h>
#include <stdint.h>
#include "edit_ref.h"

uint64_t ref_edit_dp(const uint8_t *restrict a, size_t m, const uint8_t *restrict b, size_t n,
                     uint64_t *restrict row) {
  for (size_t i = 0; i <= m; i++) row[i] = i;
  for (size_t j = 0; j < n; j++) {
    uint64_t diag = row[0];
    uint64_t left = j + 1;
    row[0] = left;
    const uint8_t bj = b[j];
    for (size_t i = 0; i < m; i++) {
      uint64_t up = row[i + 1];
      uint64_t c = diag + (a[i] != bj);
      if (up + 1 < c) c = up + 1;
      if (left + 1 < c) c = left + 1;
      diag = up;
      left = c;
      row[i + 1] = c;
    }
  }
  return row[m];
}
