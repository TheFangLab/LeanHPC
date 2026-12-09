#!/usr/bin/env bash
# Fetch pinned third-party baselines used only by the benchmarks (never by the
# verified code).  Edlib is MIT-licensed.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
EDLIB_COMMIT=0ddc23ea06abd95ab6227442acb4c27bd7607b68
dst="$root/third_party/edlib"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
if [ -f "$dst/VERSION" ] && grep -q "$EDLIB_COMMIT" "$dst/VERSION"; then
  echo "edlib already present at $EDLIB_COMMIT"
else
git -C "$tmp" init -q
git -C "$tmp" remote add origin https://github.com/Martinsos/edlib.git
git -C "$tmp" fetch -q --depth 1 origin "$EDLIB_COMMIT"
git -C "$tmp" checkout -q FETCH_HEAD
mkdir -p "$dst"
cp "$tmp/edlib/src/edlib.cpp" "$tmp/edlib/include/edlib.h" "$tmp/LICENSE" "$dst/"
git -C "$tmp" log -1 --format='%H %cd' > "$dst/VERSION"
echo "fetched edlib $(cat "$dst/VERSION")"
fi

# SIMDe (MIT, header-only): portable implementation of the x86 intrinsics, used
# by the differential tests of leanhpc_intrinsics.h in its LHPC_USE_SIMDE mode
# (the mode that also targets NEON).  Not needed to build generated code.
SIMDE_COMMIT=bf2fb00bf8cfbfe8826540b58a64f45aaee68787
sdst="$root/third_party/simde"
if [ -f "$sdst/VERSION" ] && grep -q "$SIMDE_COMMIT" "$sdst/VERSION"; then
  echo "simde already present at $SIMDE_COMMIT"
else
  stmp="$(mktemp -d)"
  git -C "$stmp" init -q
  git -C "$stmp" remote add origin https://github.com/simd-everywhere/simde.git
  git -C "$stmp" fetch -q --depth 1 origin "$SIMDE_COMMIT"
  git -C "$stmp" checkout -q FETCH_HEAD
  rm -rf "$sdst"; mkdir -p "$sdst"
  cp -r "$stmp/simde" "$stmp/COPYING" "$sdst/"
  git -C "$stmp" log -1 --format='%H %cd' > "$sdst/VERSION"
  rm -rf "$stmp"
  echo "fetched simde $(cat "$sdst/VERSION")"
fi

# Optional: A*PA2 (MPL-2.0), built with its pinned nightly Rust toolchain.
# Enable with LHPC_ASTARPA=1; requires rustup/cargo.
ASTARPA_COMMIT=bf2e14e0cbc3a9a03600dcda0641d7f89e401e63
if [ "${LHPC_ASTARPA:-0}" = 1 ]; then
  adst="$root/third_party/astarpa"
  if [ -f "$adst/VERSION" ] && grep -q "$ASTARPA_COMMIT" "$adst/VERSION"; then
    echo "astarpa already present at $ASTARPA_COMMIT"
  else
    src="$root/third_party/astarpa-src"
    if [ ! -d "$src/.git" ]; then
      git clone -q https://github.com/RagnarGrootKoerkamp/astar-pairwise-aligner.git "$src"
    fi
    git -C "$src" fetch -q origin "$ASTARPA_COMMIT" && git -C "$src" checkout -q "$ASTARPA_COMMIT"
    (cd "$src" && cargo build -q --release -p astarpa-c)
    mkdir -p "$adst"
    cp "$src/astarpa-c/astarpa.h" "$src/target/release/libastarpa_c.a" "$src/LICENSE" "$adst/"
    echo "$ASTARPA_COMMIT" > "$adst/VERSION"
    echo "built astarpa $ASTARPA_COMMIT"
  fi
fi
