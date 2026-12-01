#!/usr/bin/env bash
# Exact integer-rational normalized gap audit plus five isolated pinned
# auxiliary Lean proof candidates. This does NOT prove original H2.
# Safe from the owner's main checkout: only scratch files in .oma/.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRANCH=research/erdos1052-normalized-gap-criterion-20261129
mkdir -p "$ROOT/.oma"

git -C "$ROOT" fetch -q origin "$BRANCH"
git -C "$ROOT" show   "FETCH_HEAD:diagnostics/erdos1052_normalized_gap_criterion.py"   > "$ROOT/.oma/erdos1052-normalized-gap.py"
git -C "$ROOT" show   "FETCH_HEAD:diagnostics/check_erdos1052_normalized_gap_pinned.sh"   > "$ROOT/.oma/check-erdos1052-normalized-gap-pinned.sh"

echo "CHECKING_EXACT_RATIONAL_GAP_AND_19_25_ARITHMETIC"
python3 -I -X utf8 "$ROOT/.oma/erdos1052-normalized-gap.py"   > "$ROOT/.oma/erdos1052-normalized-gap-arithmetic.log" 2>&1 || {
    tail -n 80 "$ROOT/.oma/erdos1052-normalized-gap-arithmetic.log" >&2
    exit 1
  }
grep -Fx 'NORMALIZED_SUPPORT_GAP_EXACT_IDENTITY_ACCEPTED'   "$ROOT/.oma/erdos1052-normalized-gap-arithmetic.log"
grep -Fx   'ALL_ODD_H2_DYADIC_EXPONENTS_UP_TO_27_EXCLUDED_BY_EXACT_CERTIFICATES [1, 7, 13, 19, 25]'   "$ROOT/.oma/erdos1052-normalized-gap-arithmetic.log"

echo "CHECKING_SEVEN_PINNED_LEAN_AUXILIARY_THEOREMS"
if ! bash "$ROOT/.oma/check-erdos1052-normalized-gap-pinned.sh"   > "$ROOT/.oma/erdos1052-normalized-gap-lean-result.txt" 2>&1; then
  echo "NORMALIZED_GAP_NEW_LEAN_AUXILIARIES_NOT_YET_ACCEPTED" >&2
  grep -n -A 6 -B 2 -E 'error:|FAILED|Missing Lean|Unexpected axiom'     "$ROOT/.oma/erdos1052-normalized-gap-lean-result.txt" | tail -n 120 >&2 || true
  tail -n 40 "$ROOT/.oma/erdos1052-normalized-gap-lean-result.txt" >&2
  exit 1
fi
grep -Fx   'ERDOS1052_NORMALIZED_GAP_AND_ODD_SMALL_SEVEN_LEMMAS_LEAN_KERNEL_ACCEPTED'   "$ROOT/.oma/erdos1052-normalized-gap-lean-result.txt"
echo "ERDOS1052_NORMALIZED_GAP_ALL_SEVEN_AUXILIARIES_KERNEL_ACCEPTED"
echo "ORIGINAL_H2_UNIFORM_UPPER_BOUND_STILL_UNPROVED"
