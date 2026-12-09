#ifndef LHPC_EDIT_REF_H
#define LHPC_EDIT_REF_H
#include <stddef.h>
#include <stdint.h>
uint64_t ref_edit_dp(const uint8_t *a, size_t m, const uint8_t *b, size_t n, uint64_t *row);
#endif
