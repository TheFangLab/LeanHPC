#!/usr/bin/env bash
# Full check: build + proofs + axiom audit, escape-hatch scan, regenerate C and
# check it is up to date, differential tests.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
echo "== lake build (library, proofs, axiom audit, generator)"
lake build
echo "== escape-hatch scan"
python3 scripts/scan_escapes.py . && echo "no sorry/admit/native_decide/axiom/unsafe/extern"
echo "== regenerate C"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
lake exe lhpc "$tmp" >/dev/null
diff -r "$tmp" generated && echo "generated/ is up to date"
echo "== differential tests"
scripts/test_c.sh generated
