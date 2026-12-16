#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
flock /tmp/lean_build.lock lake build 2>&1 | tee "$tmp/build"
if grep -Ei 'warning:|error:' "$tmp/build"; then exit 1; fi
flock /tmp/lean_build.lock lake env lean VerifyAxioms.lean > "$tmp/axioms"
diff -u axioms.log "$tmp/axioms"
test "$(grep -c '^theorem ' OddPolygon.lean)" = "$(grep -c 'does not depend on any axioms$' "$tmp/axioms")"
flock /tmp/lean_build.lock lake env leanchecker --fresh OddPolygon
sha256sum -c SHA256SUMS
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  python3 $flags verify_odd_polygon_spectral_stability.py
  sha256sum -c SHA256SUMS
done
