#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp refine.py verify.py "$tmp/"
python "$tmp/refine.py" > "$tmp/run.log"
python "$tmp/verify.py" > "$tmp/independent_verification.json"
cmp verification.json "$tmp/verification.json"
cmp independent_verification.json "$tmp/independent_verification.json"
echo ALL_HIGH_DYADIC_PREFIX_CERTIFICATES_REPRODUCED
