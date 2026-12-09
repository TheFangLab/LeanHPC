#ifndef LHPC_MYERS_REF_H
#define LHPC_MYERS_REF_H
#include <stddef.h>
#include <stdint.h>
uint64_t ref_myers(const uint8_t *a, size_t m, const uint8_t *b, size_t n, uint64_t *peq, uint64_t *pv,
                   uint64_t *mv);
uint64_t ref_myers_band(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                        uint64_t *peq, uint64_t *pv, uint64_t *mv);
uint64_t ref_myers_prune(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                         uint64_t *peq, uint64_t *pv, uint64_t *mv, uint64_t *sc);
void ref_myers_x8(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n,
                  uint64_t *peq, uint64_t *pv, uint64_t *mv, uint64_t *res);
uint64_t ref_myers_path(const uint8_t *a, uint64_t m, const uint8_t *b, uint64_t n, uint64_t *peq, uint64_t *pv,
                        uint64_t *mv, uint64_t *vh, uint64_t *hh, uint8_t *ops);

#endif
