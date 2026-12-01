#!/usr/bin/env bash
# Exact even-e H2 source arithmetic + SEVEN pinned supplementary Lean candidates.
# Safe to run from the owner's main checkout: writes only .oma/.
# DOES NOT assert the original H2 global upper bound.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRANCH=research/erdos1052-three-class-source-7702-21566-20261129
mkdir -p "$ROOT/.oma"
git -C "$ROOT" fetch -q origin "$BRANCH"

get() {
  git -C "$ROOT" show "FETCH_HEAD:diagnostics/$1" > "$ROOT/.oma/$1"
}

get erdos1052_even_e_lp_claim_audit.py
get erdos1052_a750_a778_even_e_certificates.py
get erdos1052_corrected_even_e_lp_countermodels.py
get check_erdos1052_three_class_source_pinned.sh
get erdos1052_three_class_source_7702_21566.py

python3 -I -X utf8 "$ROOT/.oma/erdos1052_even_e_lp_claim_audit.py"   > "$ROOT/.oma/erdos1052_even_e_lp_claim.log" 2>&1 || {
    tail -n 90 "$ROOT/.oma/erdos1052_even_e_lp_claim.log" >&2
    exit 1
  }
grep -Fx 'EVEN_E_H2_SOURCE_CLASS_AND_NEW_COLLISION_FAMILIES_ACCEPTED'   "$ROOT/.oma/erdos1052_even_e_lp_claim.log"

python3 -I -X utf8 "$ROOT/.oma/erdos1052_a750_a778_even_e_certificates.py"   > "$ROOT/.oma/erdos1052_a750_a778.log" 2>&1 || {
    tail -n 90 "$ROOT/.oma/erdos1052_a750_a778.log" >&2
    exit 1
  }
grep -Fx 'ALL_EVEN_E_NOT_DIVISIBLE_BY_EIGHT_A750_A778_ODD_MULTIPLES_EXCLUDED'   "$ROOT/.oma/erdos1052_a750_a778.log"

python3 -I -X utf8 "$ROOT/.oma/erdos1052_corrected_even_e_lp_countermodels.py" \
  > "$ROOT/.oma/erdos1052_even_e_local_lp_countermodels.log" 2>&1 || {
    tail -n 90 "$ROOT/.oma/erdos1052_even_e_local_lp_countermodels.log" >&2
    exit 1
  }
grep -Fx 'TWO_EVEN_E_SOURCE_AWARE_LOCAL_LP_COUNTERMODELS_ACCEPTED' \
  "$ROOT/.oma/erdos1052_even_e_local_lp_countermodels.log"

python3 -I -X utf8 "$ROOT/.oma/erdos1052_three_class_source_7702_21566.py" \
  > "$ROOT/.oma/erdos1052_three_class_source_arithmetic.log" 2>&1 || {
    tail -n 90 "$ROOT/.oma/erdos1052_three_class_source_arithmetic.log" >&2
    exit 1
  }
grep -Fx 'ALL_8_NOT_DIVIDING_E_A7702_A21566_ODD_MULTIPLE_FAMILIES_EXCLUDED' \
  "$ROOT/.oma/erdos1052_three_class_source_arithmetic.log"

echo "VERIFYING_TWELVE_PINNED_THREE_CLASS_SOURCE_AUXILIARY_LEMMAS"
if ! bash "$ROOT/.oma/check_erdos1052_three_class_source_pinned.sh"     > "$ROOT/.oma/erdos1052_even_e_source_lean.log" 2>&1; then
  echo "EVEN_E_SOURCE_LEAN_CANDIDATES_NOT_ACCEPTED" >&2
  grep -n -A 6 -B 2 -E 'error:|FAILED|Missing Lean|Unexpected axiom'     "$ROOT/.oma/erdos1052_even_e_source_lean.log" | tail -n 130 >&2 || true
  tail -n 55 "$ROOT/.oma/erdos1052_even_e_source_lean.log" >&2
  exit 1
fi
grep -Fx 'ERDOS1052_ALL_THREE_FIVE_CLASSES_TWELVE_LEMMAS_LEAN_KERNEL_ACCEPTED'   "$ROOT/.oma/erdos1052_even_e_source_lean.log"
echo "ERDOS1052_THREE_FIVE_CLASSES_CERTIFICATES_AND_TWELVE_LEMMAS_ACCEPTED"
echo "ORIGINAL_H2_UPPER_BOUND_STILL_UNPROVED"
