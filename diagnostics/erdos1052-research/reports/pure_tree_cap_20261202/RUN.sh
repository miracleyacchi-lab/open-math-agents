#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > verification.regen.json
cmp verification.json verification.regen.json
python verify.py > independent.regen.json
cmp independent.json independent.regen.json
sha256sum -c SHA256SUMS
rm verification.regen.json independent.regen.json
printf 'ALL_PURE_TREE_UPPER_BOUND_CERTIFICATES_REPRODUCED\n'
