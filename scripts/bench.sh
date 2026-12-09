#!/usr/bin/env bash
# Build and run the benchmarks (generated kernels vs hand-written C vs Edlib).
# Usage: scripts/bench.sh [min_seconds_per_point] [cpu]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
sec="${1:-0.5}"; cpu="${2:-2}"
"$root/scripts/fetch_third_party.sh" >/dev/null
out="$root/build/bench"; mkdir -p "$out" "$root/bench/results"
FLAGS="-O3 -march=native"
APA_DEF=""; APA_LIB=""
if [ -f "$root/third_party/astarpa/libastarpa_c.a" ]; then
  APA_DEF="-DHAVE_ASTARPA -I$root/third_party/astarpa"
  APA_LIB="$root/third_party/astarpa/libastarpa_c.a -lpthread -ldl -lm"
fi
pin=""; command -v taskset >/dev/null && pin="taskset -c $cpu"
for cc in gcc clang; do
  command -v $cc >/dev/null || continue
  cxx=$([ $cc = gcc ] && echo g++ || echo clang++)
  $cxx $FLAGS -c "$root/third_party/edlib/edlib.cpp" -I"$root/third_party/edlib" -o "$out/edlib_$cc.o"
  for k in dp myers; do
    $cc $FLAGS -std=c11 $APA_DEF -I"$root/generated" -I"$root/third_party/edlib" -c "$root/c/bench/bench_$k.c" -o "$out/b_$k.o"
    $cc $FLAGS -std=c11 -c "$root/generated/lhpc_$k.c" -o "$out/g_$k.o"
    $cc $FLAGS -std=c11 -c "$root/c/ref/edit_dp_ref.c" -o "$out/r_dp.o"
    $cc $FLAGS -std=c11 -c "$root/c/ref/myers_ref.c" -o "$out/r_my.o"
    $cc $FLAGS -std=c11 -c "$root/c/ref/myers_band_ref.c" -o "$out/r_myb.o"
    $cc $FLAGS -std=c11 -c "$root/c/ref/myers_prune_ref.c" -o "$out/r_myp.o"
    $cxx $FLAGS -o "$out/bench_${k}_$cc" "$out/b_$k.o" "$out/g_$k.o" "$out/r_dp.o" "$out/r_my.o" "$out/r_myb.o" \
      "$out/r_myp.o" "$out/edlib_$cc.o" $APA_LIB
    echo "== $k ($cc $FLAGS)"
    $pin "$out/bench_${k}_$cc" "$sec" | tee "$root/bench/results/${k}_$cc.txt"
  done
  # eight-lane kernel (P6)
  $cc $FLAGS -std=c11 $APA_DEF -I"$root/generated" -I"$root/third_party/edlib" -c "$root/c/bench/bench_x8.c" -o "$out/b_x8.o"
  $cc $FLAGS -std=c11 -c "$root/c/ref/myers_x8_ref.c" -o "$out/r_myx8.o"
  $cxx $FLAGS -o "$out/bench_x8_$cc" "$out/b_x8.o" "$out/g_myers.o" "$out/r_myx8.o" "$out/edlib_$cc.o" $APA_LIB
  echo "== x8 ($cc $FLAGS)"
  $pin "$out/bench_x8_$cc" "$sec" | tee "$root/bench/results/x8_$cc.txt"
  # optimal alignment (P7)
  $cc $FLAGS -std=c11 $APA_DEF -I"$root/generated" -I"$root/third_party/edlib" -c "$root/c/bench/bench_path.c" -o "$out/b_path.o"
  $cc $FLAGS -std=c11 -c "$root/c/ref/myers_path_ref.c" -o "$out/r_mypath.o"
  $cxx $FLAGS -o "$out/bench_path_$cc" "$out/b_path.o" "$out/g_myers.o" "$out/r_mypath.o" "$out/edlib_$cc.o" $APA_LIB
  echo "== path ($cc $FLAGS)"
  $pin "$out/bench_path_$cc" "$sec" | tee "$root/bench/results/path_$cc.txt"
  # v2 SIMD smoke kernels, in each mode of leanhpc_intrinsics.h
  : > "$root/bench/results/simd_$cc.txt"
  simde="$root/third_party/simde"
  for mode in native scalar simde; do
    case $mode in
      native) MF="" ;;
      scalar) MF="-DLHPC_FORCE_SCALAR" ;;
      simde) [ -f "$simde/simde/x86/avx2.h" ] || continue; MF="-DLHPC_USE_SIMDE -I$simde" ;;
    esac
    $cc $FLAGS -std=c11 $MF -I"$root/generated" -o "$out/bench_simd_${mode}_$cc" "$root/c/bench/bench_simd.c" \
      "$root/generated/lhpc_simd.c"
    echo "== simd/$mode ($cc $FLAGS $MF)"
    $pin "$out/bench_simd_${mode}_$cc" "$sec" | tee -a "$root/bench/results/simd_$cc.txt"
  done
done
