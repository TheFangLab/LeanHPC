#!/usr/bin/env bash
# Differential tests of the generated C against the (proved-equivalent) Lean
# interpreter, under several compilers and the sanitizers.  The SIMD library is
# additionally tested in every mode of leanhpc_intrinsics.h: native AVX2,
# portable C (forced or for lack of AVX2), and SIMDe (if third_party/simde is
# present, see scripts/fetch_third_party.sh), with and without native AVX2.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
gen="${1:-$root/generated}"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
WARN="-std=c11 -Wall -Wextra -Werror -pedantic"
SAN="-fsanitize=undefined,address -fno-sanitize-recover=all"
configs=("gcc -O2" "gcc -O3 -march=native" "gcc -O1 $SAN")
if command -v clang >/dev/null; then
  configs+=("clang -O2" "clang -O1 $SAN")
fi
simd_configs=("gcc -O3 -march=native -DLHPC_FORCE_SCALAR" "gcc -O1 -march=native $SAN")
if command -v clang >/dev/null; then
  simd_configs+=("clang -O2 -march=native" "clang -O1 -march=native $SAN")
fi
simde="$root/third_party/simde"
if [ -f "$simde/simde/x86/avx2.h" ]; then
  simd_configs+=("gcc -O2 -march=native -DLHPC_USE_SIMDE -I$simde"
                 "gcc -O2 -DLHPC_USE_SIMDE -I$simde -Wno-psabi"
                 "gcc -O1 -DLHPC_USE_SIMDE -I$simde -Wno-psabi $SAN")
  if command -v clang >/dev/null; then
    # SIMDe's loop-vectorisation hints may be declined by clang (-Wpass-failed)
    simd_configs+=("clang -O2 -DLHPC_USE_SIMDE -I$simde -Wno-pass-failed")
  fi
else
  echo "note: $simde not found, skipping the SIMDe configurations"
fi
fail=0
run() {
  local t="$1" cc="$2"
  # shellcheck disable=SC2086
  if ! $cc $WARN -o "$out/t" "$gen/test_lhpc_$t.c" "$gen/lhpc_$t.c"; then
    echo "[$t | $cc] COMPILE ERROR"; fail=1; return
  fi
  if ! r="$("$out/t")"; then fail=1; fi
  echo "[$t | $cc] $r"
  rm -f "$out/t"
}
for t in basic dp myers simd; do
  for cc in "${configs[@]}"; do run "$t" "$cc"; done
done
for cc in "${simd_configs[@]}"; do run simd "$cc"; done
exit $fail
