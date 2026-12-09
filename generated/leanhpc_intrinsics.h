/* leanhpc_intrinsics.h -- C implementations of the Lean-HPC builtins (lhpc_*).
 *
 * Every function implements one entry of the operator table LeanHPC.Vec
 * (LeanHPC/Vec/Ops.lean), which is the semantics given to it by both the Core
 * IR and MiniC.  That this file implements that table is a trusted assumption
 * (docs/TCB.md); it is exercised by the differential tests in every mode.
 *
 * A vector is 256 bits; lane j of width w is bits [w*j, w*j + w), i.e. lane 0
 * is the least significant, and a vector load of a w-bit array puts element
 * i + j in lane j.
 *
 * Modes (chosen at compile time):
 *   LHPC_USE_SIMDE      SIMDe <simde/x86/avx2.h>: native AVX2 on x86, NEON on
 *                       AArch64, portable C elsewhere;
 *   __AVX2__            native AVX2 intrinsics (unless LHPC_FORCE_SCALAR);
 *   otherwise           portable C11 (byte arrays; lanes accessed with memcpy on
 *                       little-endian hosts, assembled byte by byte elsewhere).
 *
 * Preconditions are those of the IR semantics, which a verified kernel never
 * violates: lhpc_ctz64 / lhpc_clz64 are never called on 0, and vector loads
 * and stores only touch in-bounds, (for loads) initialised elements.
 */
#ifndef LEANHPC_INTRINSICS_H
#define LEANHPC_INTRINSICS_H

#include <stdint.h>

/* ---------------------------------------------------------------- scalars */

static inline uint64_t lhpc_ctz64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
  return (uint64_t)__builtin_ctzll(x);
#else
  uint64_t n = 0;
  while (!(x & 1u)) { x >>= 1; n++; }
  return n;
#endif
}

static inline uint64_t lhpc_clz64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
  return (uint64_t)__builtin_clzll(x);
#else
  uint64_t n = 0;
  while (!(x >> 63)) { x <<= 1; n++; }
  return n;
#endif
}

static inline uint64_t lhpc_popcnt64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
  return (uint64_t)__builtin_popcountll(x);
#else
  uint64_t n = 0;
  while (x) { n += x & 1u; x >>= 1; }
  return n;
#endif
}

/* ---------------------------------------------------------------- vectors */

#if defined(LHPC_USE_SIMDE)
#if defined(__GNUC__)
/* without native AVX, GCC and Clang note that the (internal, static inline)
   functions below pass vectors in a non-AVX ABI; this is harmless here */
#pragma GCC diagnostic ignored "-Wpsabi"
#endif
#include <simde/x86/avx2.h>
#define LHPC_MM(f) simde_mm256_##f
#define LHPC_MM128(f) simde_mm_##f
#define LHPC_SIMD 1
#elif defined(__AVX2__) && !defined(LHPC_FORCE_SCALAR)
#include <immintrin.h>
typedef __m256i simde__m256i;
#define LHPC_MM(f) _mm256_##f
#define LHPC_MM128(f) _mm_##f
#define LHPC_SIMD 1
#else
typedef struct { uint8_t b[32]; } simde__m256i;
#define LHPC_SIMD 0
#endif

#if LHPC_SIMD

/* loads and stores (unaligned) */
static inline simde__m256i lhpc_vload_u8(const uint8_t *p, uint64_t i) { return LHPC_MM(loadu_si256)((const void *)(p + i)); }
static inline simde__m256i lhpc_vload_u16(const uint16_t *p, uint64_t i) { return LHPC_MM(loadu_si256)((const void *)(p + i)); }
static inline simde__m256i lhpc_vload_u32(const uint32_t *p, uint64_t i) { return LHPC_MM(loadu_si256)((const void *)(p + i)); }
static inline simde__m256i lhpc_vload_u64(const uint64_t *p, uint64_t i) { return LHPC_MM(loadu_si256)((const void *)(p + i)); }
static inline void lhpc_vstore_u8(uint8_t *p, uint64_t i, simde__m256i v) { LHPC_MM(storeu_si256)((void *)(p + i), v); }
static inline void lhpc_vstore_u16(uint16_t *p, uint64_t i, simde__m256i v) { LHPC_MM(storeu_si256)((void *)(p + i), v); }
static inline void lhpc_vstore_u32(uint32_t *p, uint64_t i, simde__m256i v) { LHPC_MM(storeu_si256)((void *)(p + i), v); }
static inline void lhpc_vstore_u64(uint64_t *p, uint64_t i, simde__m256i v) { LHPC_MM(storeu_si256)((void *)(p + i), v); }

/* broadcasts (the casts wrap modulo 2^w on the two's complement platforms of docs/TCB.md) */
static inline simde__m256i lhpc_vsplat_u8(uint8_t x) { return LHPC_MM(set1_epi8)((char)x); }
static inline simde__m256i lhpc_vsplat_u16(uint16_t x) { return LHPC_MM(set1_epi16)((short)x); }
static inline simde__m256i lhpc_vsplat_u32(uint32_t x) { return LHPC_MM(set1_epi32)((int)x); }
static inline simde__m256i lhpc_vsplat_u64(uint64_t x) { return LHPC_MM(set1_epi64x)((long long)x); }

/* bitwise */
static inline simde__m256i lhpc_vand(simde__m256i a, simde__m256i b) { return LHPC_MM(and_si256)(a, b); }
static inline simde__m256i lhpc_vor(simde__m256i a, simde__m256i b) { return LHPC_MM(or_si256)(a, b); }
static inline simde__m256i lhpc_vandnot(simde__m256i a, simde__m256i b) { return LHPC_MM(andnot_si256)(a, b); }
static inline simde__m256i lhpc_vxor(simde__m256i a, simde__m256i b) { return LHPC_MM(xor_si256)(a, b); }

/* whole-vector shift up by one lane, zero fill: [0 : lo] then byte-align across the halves */
static inline simde__m256i lhpc_vshiftl1_u8(simde__m256i a) {
  return LHPC_MM(alignr_epi8)(a, LHPC_MM(permute2x128_si256)(a, a, 0x08), 15);
}
static inline simde__m256i lhpc_vshiftl1_u16(simde__m256i a) {
  return LHPC_MM(alignr_epi8)(a, LHPC_MM(permute2x128_si256)(a, a, 0x08), 14);
}
static inline simde__m256i lhpc_vshiftl1_u32(simde__m256i a) {
  return LHPC_MM(alignr_epi8)(a, LHPC_MM(permute2x128_si256)(a, a, 0x08), 12);
}
static inline simde__m256i lhpc_vrev_u32(simde__m256i a) {
  return LHPC_MM(permutevar8x32_epi32)(a, LHPC_MM(setr_epi32)(7, 6, 5, 4, 3, 2, 1, 0));
}

/* unsigned saturating arithmetic, min / max */
static inline simde__m256i lhpc_vadds_u8(simde__m256i a, simde__m256i b) { return LHPC_MM(adds_epu8)(a, b); }
static inline simde__m256i lhpc_vsubs_u8(simde__m256i a, simde__m256i b) { return LHPC_MM(subs_epu8)(a, b); }
static inline simde__m256i lhpc_vmax_u8(simde__m256i a, simde__m256i b) { return LHPC_MM(max_epu8)(a, b); }
static inline simde__m256i lhpc_vmin_u8(simde__m256i a, simde__m256i b) { return LHPC_MM(min_epu8)(a, b); }
static inline simde__m256i lhpc_vadds_u16(simde__m256i a, simde__m256i b) { return LHPC_MM(adds_epu16)(a, b); }
static inline simde__m256i lhpc_vsubs_u16(simde__m256i a, simde__m256i b) { return LHPC_MM(subs_epu16)(a, b); }
static inline simde__m256i lhpc_vmax_u16(simde__m256i a, simde__m256i b) { return LHPC_MM(max_epu16)(a, b); }
static inline simde__m256i lhpc_vcmpeq_u16(simde__m256i a, simde__m256i b) { return LHPC_MM(cmpeq_epi16)(a, b); }

/* signed 8-bit lanes */
static inline simde__m256i lhpc_vadd_i8(simde__m256i a, simde__m256i b) { return LHPC_MM(add_epi8)(a, b); }
static inline simde__m256i lhpc_vsub_i8(simde__m256i a, simde__m256i b) { return LHPC_MM(sub_epi8)(a, b); }
static inline simde__m256i lhpc_vmax_i8(simde__m256i a, simde__m256i b) { return LHPC_MM(max_epi8)(a, b); }
static inline simde__m256i lhpc_vmin_i8(simde__m256i a, simde__m256i b) { return LHPC_MM(min_epi8)(a, b); }
static inline simde__m256i lhpc_vcmpgt_i8(simde__m256i a, simde__m256i b) { return LHPC_MM(cmpgt_epi8)(a, b); }
static inline simde__m256i lhpc_vcmpeq_u8(simde__m256i a, simde__m256i b) { return LHPC_MM(cmpeq_epi8)(a, b); }

/* 32-bit lanes */
static inline simde__m256i lhpc_vadd_i32(simde__m256i a, simde__m256i b) { return LHPC_MM(add_epi32)(a, b); }
static inline simde__m256i lhpc_vsub_i32(simde__m256i a, simde__m256i b) { return LHPC_MM(sub_epi32)(a, b); }
static inline simde__m256i lhpc_vmax_i32(simde__m256i a, simde__m256i b) { return LHPC_MM(max_epi32)(a, b); }
static inline simde__m256i lhpc_vmin_i32(simde__m256i a, simde__m256i b) { return LHPC_MM(min_epi32)(a, b); }
static inline simde__m256i lhpc_vcmpgt_i32(simde__m256i a, simde__m256i b) { return LHPC_MM(cmpgt_epi32)(a, b); }
static inline simde__m256i lhpc_vcmpeq_i32(simde__m256i a, simde__m256i b) { return LHPC_MM(cmpeq_epi32)(a, b); }

/* byte shuffle within 128-bit halves, blend, multiply-add */
static inline simde__m256i lhpc_vshuffle_u8(simde__m256i a, simde__m256i b) { return LHPC_MM(shuffle_epi8)(a, b); }
static inline simde__m256i lhpc_vblendv_u8(simde__m256i a, simde__m256i b, simde__m256i m) { return LHPC_MM(blendv_epi8)(a, b, m); }
static inline simde__m256i lhpc_vmaddubs_u8i8(simde__m256i a, simde__m256i b) { return LHPC_MM(maddubs_epi16)(a, b); }
static inline simde__m256i lhpc_vmadd_i16(simde__m256i a, simde__m256i b) { return LHPC_MM(madd_epi16)(a, b); }

/* reductions to uint32_t */
static inline uint32_t lhpc__low32(simde__m256i x) { return (uint32_t)LHPC_MM128(cvtsi128_si32)(LHPC_MM(castsi256_si128)(x)); }
static inline uint32_t lhpc_vmovemask_u8(simde__m256i a) { return (uint32_t)LHPC_MM(movemask_epi8)(a); }
static inline uint32_t lhpc_vhmax_u8(simde__m256i a) {
  simde__m256i x = LHPC_MM(max_epu8)(a, LHPC_MM(permute2x128_si256)(a, a, 0x01));
  x = LHPC_MM(max_epu8)(x, LHPC_MM(srli_si256)(x, 8));
  x = LHPC_MM(max_epu8)(x, LHPC_MM(srli_si256)(x, 4));
  x = LHPC_MM(max_epu8)(x, LHPC_MM(srli_si256)(x, 2));
  x = LHPC_MM(max_epu8)(x, LHPC_MM(srli_si256)(x, 1));
  return lhpc__low32(x) & 0xFFu;
}
static inline uint32_t lhpc_vhmax_u16(simde__m256i a) {
  simde__m256i x = LHPC_MM(max_epu16)(a, LHPC_MM(permute2x128_si256)(a, a, 0x01));
  x = LHPC_MM(max_epu16)(x, LHPC_MM(srli_si256)(x, 8));
  x = LHPC_MM(max_epu16)(x, LHPC_MM(srli_si256)(x, 4));
  x = LHPC_MM(max_epu16)(x, LHPC_MM(srli_si256)(x, 2));
  return lhpc__low32(x) & 0xFFFFu;
}
static inline uint32_t lhpc_vhmax_i32(simde__m256i a) {
  simde__m256i x = LHPC_MM(max_epi32)(a, LHPC_MM(permute2x128_si256)(a, a, 0x01));
  x = LHPC_MM(max_epi32)(x, LHPC_MM(srli_si256)(x, 8));
  x = LHPC_MM(max_epi32)(x, LHPC_MM(srli_si256)(x, 4));
  return lhpc__low32(x);
}
static inline uint32_t lhpc_vhsum_i32(simde__m256i a) {
  simde__m256i x = LHPC_MM(add_epi32)(a, LHPC_MM(permute2x128_si256)(a, a, 0x01));
  x = LHPC_MM(add_epi32)(x, LHPC_MM(srli_si256)(x, 8));
  x = LHPC_MM(add_epi32)(x, LHPC_MM(srli_si256)(x, 4));
  return lhpc__low32(x);
}
static inline uint32_t lhpc_vlane7_u32(simde__m256i a) {
  return (uint32_t)LHPC_MM128(extract_epi32)(LHPC_MM(extracti128_si256)(a, 1), 3);
}

#else /* portable C11 */

#include <string.h>

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
/* Little-endian host: the bytes of lane j are the host representation of its
 * value, so lanes are accessed with memcpy (compiled to plain loads/stores). */
static inline uint64_t lhpc__get(const simde__m256i *v, unsigned w, unsigned j) {
  switch (w) {
    case 1: return v->b[j];
    case 2: { uint16_t x; memcpy(&x, v->b + 2 * j, 2); return x; }
    case 4: { uint32_t x; memcpy(&x, v->b + 4 * j, 4); return x; }
    default: { uint64_t x; memcpy(&x, v->b + 8 * j, 8); return x; }
  }
}
static inline void lhpc__set(simde__m256i *v, unsigned w, unsigned j, uint64_t x) {
  switch (w) {
    case 1: v->b[j] = (uint8_t)x; break;
    case 2: { uint16_t y = (uint16_t)x; memcpy(v->b + 2 * j, &y, 2); break; }
    case 4: { uint32_t y = (uint32_t)x; memcpy(v->b + 4 * j, &y, 4); break; }
    default: memcpy(v->b + 8 * j, &x, 8); break;
  }
}
#define LHPC__LE 1
#else
/* lane j of width w bytes, little-endian assembly of the bytes */
static inline uint64_t lhpc__get(const simde__m256i *v, unsigned w, unsigned j) {
  uint64_t r = 0;
  for (unsigned k = 0; k < w; k++) r |= (uint64_t)v->b[j * w + k] << (8 * k);
  return r;
}
static inline void lhpc__set(simde__m256i *v, unsigned w, unsigned j, uint64_t x) {
  for (unsigned k = 0; k < w; k++) v->b[j * w + k] = (uint8_t)(x >> (8 * k));
}
#define LHPC__LE 0
#endif
/* signed value of a `bits`-bit pattern */
static inline int64_t lhpc__sx(uint64_t x, unsigned bits) {
  return (x >> (bits - 1)) ? (int64_t)x - ((int64_t)1 << bits) : (int64_t)x;
}

#if LHPC__LE
/* element i + j is lane j: on a little-endian host, the memory image */
static inline simde__m256i lhpc_vload_u8(const uint8_t *p, uint64_t i) { simde__m256i r; memcpy(r.b, p + i, 32); return r; }
static inline simde__m256i lhpc_vload_u16(const uint16_t *p, uint64_t i) { simde__m256i r; memcpy(r.b, p + i, 32); return r; }
static inline simde__m256i lhpc_vload_u32(const uint32_t *p, uint64_t i) { simde__m256i r; memcpy(r.b, p + i, 32); return r; }
static inline simde__m256i lhpc_vload_u64(const uint64_t *p, uint64_t i) { simde__m256i r; memcpy(r.b, p + i, 32); return r; }
static inline void lhpc_vstore_u8(uint8_t *p, uint64_t i, simde__m256i v) { memcpy(p + i, v.b, 32); }
static inline void lhpc_vstore_u16(uint16_t *p, uint64_t i, simde__m256i v) { memcpy(p + i, v.b, 32); }
static inline void lhpc_vstore_u32(uint32_t *p, uint64_t i, simde__m256i v) { memcpy(p + i, v.b, 32); }
static inline void lhpc_vstore_u64(uint64_t *p, uint64_t i, simde__m256i v) { memcpy(p + i, v.b, 32); }
#else
static inline simde__m256i lhpc_vload_u8(const uint8_t *p, uint64_t i) { simde__m256i r; for (unsigned j = 0; j < 32; j++) lhpc__set(&r, 1, j, p[i + j]); return r; }
static inline simde__m256i lhpc_vload_u16(const uint16_t *p, uint64_t i) { simde__m256i r; for (unsigned j = 0; j < 16; j++) lhpc__set(&r, 2, j, p[i + j]); return r; }
static inline simde__m256i lhpc_vload_u32(const uint32_t *p, uint64_t i) { simde__m256i r; for (unsigned j = 0; j < 8; j++) lhpc__set(&r, 4, j, p[i + j]); return r; }
static inline simde__m256i lhpc_vload_u64(const uint64_t *p, uint64_t i) { simde__m256i r; for (unsigned j = 0; j < 4; j++) lhpc__set(&r, 8, j, p[i + j]); return r; }
static inline void lhpc_vstore_u8(uint8_t *p, uint64_t i, simde__m256i v) { for (unsigned j = 0; j < 32; j++) p[i + j] = (uint8_t)lhpc__get(&v, 1, j); }
static inline void lhpc_vstore_u16(uint16_t *p, uint64_t i, simde__m256i v) { for (unsigned j = 0; j < 16; j++) p[i + j] = (uint16_t)lhpc__get(&v, 2, j); }
static inline void lhpc_vstore_u32(uint32_t *p, uint64_t i, simde__m256i v) { for (unsigned j = 0; j < 8; j++) p[i + j] = (uint32_t)lhpc__get(&v, 4, j); }
static inline void lhpc_vstore_u64(uint64_t *p, uint64_t i, simde__m256i v) { for (unsigned j = 0; j < 4; j++) p[i + j] = lhpc__get(&v, 8, j); }
#endif

static inline simde__m256i lhpc__splat(unsigned w, uint64_t x) { simde__m256i r; for (unsigned j = 0; j < 32 / w; j++) lhpc__set(&r, w, j, x); return r; }
static inline simde__m256i lhpc_vsplat_u8(uint8_t x) { return lhpc__splat(1, x); }
static inline simde__m256i lhpc_vsplat_u16(uint16_t x) { return lhpc__splat(2, x); }
static inline simde__m256i lhpc_vsplat_u32(uint32_t x) { return lhpc__splat(4, x); }
static inline simde__m256i lhpc_vsplat_u64(uint64_t x) { return lhpc__splat(8, x); }

static inline simde__m256i lhpc_vand(simde__m256i a, simde__m256i b) { for (unsigned j = 0; j < 32; j++) a.b[j] &= b.b[j]; return a; }
static inline simde__m256i lhpc_vor(simde__m256i a, simde__m256i b) { for (unsigned j = 0; j < 32; j++) a.b[j] |= b.b[j]; return a; }
static inline simde__m256i lhpc_vandnot(simde__m256i a, simde__m256i b) { for (unsigned j = 0; j < 32; j++) a.b[j] = (uint8_t)(~a.b[j] & b.b[j]); return a; }
static inline simde__m256i lhpc_vxor(simde__m256i a, simde__m256i b) { for (unsigned j = 0; j < 32; j++) a.b[j] ^= b.b[j]; return a; }

static inline simde__m256i lhpc_vshiftl1_u8(simde__m256i a) { simde__m256i r; r.b[0] = 0; for (unsigned j = 1; j < 32; j++) r.b[j] = a.b[j - 1]; return r; }
static inline simde__m256i lhpc_vshiftl1_u16(simde__m256i a) { simde__m256i r; r.b[0] = 0; r.b[1] = 0; for (unsigned j = 2; j < 32; j++) r.b[j] = a.b[j - 2]; return r; }
static inline simde__m256i lhpc_vshiftl1_u32(simde__m256i a) { simde__m256i r; for (unsigned j = 0; j < 4; j++) r.b[j] = 0; for (unsigned j = 4; j < 32; j++) r.b[j] = a.b[j - 4]; return r; }
static inline simde__m256i lhpc_vrev_u32(simde__m256i a) { simde__m256i r; for (unsigned j = 0; j < 8; j++) lhpc__set(&r, 4, j, lhpc__get(&a, 4, 7 - j)); return r; }

/* lane-wise binary operation on unsigned lane values; f gets (x, y, lane width in bits) */
#define LHPC__MAP2(w, expr)                                         \
  simde__m256i r;                                                   \
  for (unsigned j = 0; j < 32 / (w); j++) {                         \
    uint64_t x = lhpc__get(&a, (w), j), y = lhpc__get(&b, (w), j);  \
    lhpc__set(&r, (w), j, (uint64_t)(expr));                        \
  }                                                                 \
  return r

static inline simde__m256i lhpc_vadds_u8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, x + y > 0xFFu ? 0xFFu : x + y); }
static inline simde__m256i lhpc_vsubs_u8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, x > y ? x - y : 0u); }
static inline simde__m256i lhpc_vmax_u8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, x > y ? x : y); }
static inline simde__m256i lhpc_vmin_u8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, x < y ? x : y); }
static inline simde__m256i lhpc_vadds_u16(simde__m256i a, simde__m256i b) { LHPC__MAP2(2, x + y > 0xFFFFu ? 0xFFFFu : x + y); }
static inline simde__m256i lhpc_vsubs_u16(simde__m256i a, simde__m256i b) { LHPC__MAP2(2, x > y ? x - y : 0u); }
static inline simde__m256i lhpc_vmax_u16(simde__m256i a, simde__m256i b) { LHPC__MAP2(2, x > y ? x : y); }
static inline simde__m256i lhpc_vcmpeq_u16(simde__m256i a, simde__m256i b) { LHPC__MAP2(2, x == y ? 0xFFFFu : 0u); }
static inline simde__m256i lhpc_vadd_i8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, (x + y) & 0xFFu); }
static inline simde__m256i lhpc_vsub_i8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, (x - y) & 0xFFu); }
static inline simde__m256i lhpc_vmax_i8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, lhpc__sx(x, 8) > lhpc__sx(y, 8) ? x : y); }
static inline simde__m256i lhpc_vmin_i8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, lhpc__sx(x, 8) < lhpc__sx(y, 8) ? x : y); }
static inline simde__m256i lhpc_vcmpgt_i8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, lhpc__sx(x, 8) > lhpc__sx(y, 8) ? 0xFFu : 0u); }
static inline simde__m256i lhpc_vcmpeq_u8(simde__m256i a, simde__m256i b) { LHPC__MAP2(1, x == y ? 0xFFu : 0u); }
static inline simde__m256i lhpc_vadd_i32(simde__m256i a, simde__m256i b) { LHPC__MAP2(4, (x + y) & 0xFFFFFFFFu); }
static inline simde__m256i lhpc_vsub_i32(simde__m256i a, simde__m256i b) { LHPC__MAP2(4, (x - y) & 0xFFFFFFFFu); }
static inline simde__m256i lhpc_vmax_i32(simde__m256i a, simde__m256i b) { LHPC__MAP2(4, lhpc__sx(x, 32) > lhpc__sx(y, 32) ? x : y); }
static inline simde__m256i lhpc_vmin_i32(simde__m256i a, simde__m256i b) { LHPC__MAP2(4, lhpc__sx(x, 32) < lhpc__sx(y, 32) ? x : y); }
static inline simde__m256i lhpc_vcmpgt_i32(simde__m256i a, simde__m256i b) { LHPC__MAP2(4, lhpc__sx(x, 32) > lhpc__sx(y, 32) ? 0xFFFFFFFFu : 0u); }
static inline simde__m256i lhpc_vcmpeq_i32(simde__m256i a, simde__m256i b) { LHPC__MAP2(4, x == y ? 0xFFFFFFFFu : 0u); }

static inline simde__m256i lhpc_vshuffle_u8(simde__m256i a, simde__m256i b) {
  simde__m256i r;
  for (unsigned j = 0; j < 32; j++) {
    uint8_t c = b.b[j];
    r.b[j] = (c & 0x80u) ? 0u : a.b[16 * (j / 16) + (c & 15u)];
  }
  return r;
}
static inline simde__m256i lhpc_vblendv_u8(simde__m256i a, simde__m256i b, simde__m256i m) {
  for (unsigned j = 0; j < 32; j++) if (m.b[j] & 0x80u) a.b[j] = b.b[j];
  return a;
}
static inline simde__m256i lhpc_vmaddubs_u8i8(simde__m256i a, simde__m256i b) {
  simde__m256i r;
  for (unsigned j = 0; j < 16; j++) {
    int64_t s = (int64_t)a.b[2 * j] * lhpc__sx(b.b[2 * j], 8) + (int64_t)a.b[2 * j + 1] * lhpc__sx(b.b[2 * j + 1], 8);
    if (s > 32767) s = 32767;
    if (s < -32768) s = -32768;
    lhpc__set(&r, 2, j, (uint64_t)s & 0xFFFFu);
  }
  return r;
}
static inline simde__m256i lhpc_vmadd_i16(simde__m256i a, simde__m256i b) {
  simde__m256i r;
  for (unsigned j = 0; j < 8; j++) {
    int64_t s = lhpc__sx(lhpc__get(&a, 2, 2 * j), 16) * lhpc__sx(lhpc__get(&b, 2, 2 * j), 16) +
                lhpc__sx(lhpc__get(&a, 2, 2 * j + 1), 16) * lhpc__sx(lhpc__get(&b, 2, 2 * j + 1), 16);
    lhpc__set(&r, 4, j, (uint64_t)s & 0xFFFFFFFFu);
  }
  return r;
}

static inline uint32_t lhpc_vmovemask_u8(simde__m256i a) {
  uint32_t m = 0;
  for (unsigned j = 0; j < 32; j++) m |= (uint32_t)(a.b[j] >> 7) << j;
  return m;
}
static inline uint32_t lhpc_vhmax_u8(simde__m256i a) {
  uint32_t m = 0;
  for (unsigned j = 0; j < 32; j++) if (a.b[j] > m) m = a.b[j];
  return m;
}
static inline uint32_t lhpc_vhmax_u16(simde__m256i a) {
  uint32_t m = 0;
  for (unsigned j = 0; j < 16; j++) { uint32_t x = (uint32_t)lhpc__get(&a, 2, j); if (x > m) m = x; }
  return m;
}
static inline uint32_t lhpc_vhmax_i32(simde__m256i a) {
  int64_t m = lhpc__sx(lhpc__get(&a, 4, 0), 32);
  for (unsigned j = 1; j < 8; j++) { int64_t x = lhpc__sx(lhpc__get(&a, 4, j), 32); if (x > m) m = x; }
  return (uint32_t)((uint64_t)m & 0xFFFFFFFFu);
}
static inline uint32_t lhpc_vhsum_i32(simde__m256i a) {
  uint32_t s = 0;
  for (unsigned j = 0; j < 8; j++) s += (uint32_t)lhpc__get(&a, 4, j);
  return s;
}
static inline uint32_t lhpc_vlane7_u32(simde__m256i a) {
  return (uint32_t)lhpc__get(&a, 4, 7);
}

#undef LHPC__MAP2
#undef LHPC__LE
#endif /* LHPC_SIMD */

#endif /* LEANHPC_INTRINSICS_H */
