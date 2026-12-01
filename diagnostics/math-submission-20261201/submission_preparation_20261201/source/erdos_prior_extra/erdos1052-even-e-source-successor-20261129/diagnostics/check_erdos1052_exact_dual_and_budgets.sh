#!/usr/bin/env bash
# Reproduce exact arithmetic-only Erdős1052 research certificates.
# May be invoked from the owner's main checkout. Changes only .oma/.
# Does NOT claim a Lean-kernel proof of the open H2 theorem.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRANCH=research/erdos1052-exact-internal-root-dual-20261129
mkdir -p "$ROOT/.oma"
git -C "$ROOT" fetch -q origin "$BRANCH"

run_file() {
  local source="$1" out="$2" marker="$3"
  git -C "$ROOT" show "FETCH_HEAD:diagnostics/$source" > "$ROOT/.oma/$source"
  python3 -I -X utf8 "$ROOT/.oma/$source" > "$ROOT/.oma/$out" 2>&1 || {
    echo "EXACT_CERTIFICATE_FAILED: $source" >&2
    tail -n 50 "$ROOT/.oma/$out" >&2
    exit 1
  }
  grep -Fq "$marker" "$ROOT/.oma/$out" || {
    echo "EXPECTED_CERTIFICATE_MARKER_MISSING: $source" >&2
    exit 1
  }
  echo "$marker"
}
run_file erdos1052_exact_internal_root_dual_100k.py \
  e1052-rational-dual.log EXACT_DUAL_ALL_92_ROOT_CONSTRAINTS_ACCEPTED
run_file erdos1052_47prime_common_source_mock.py \
  e1052-47prime-mock.log EXACT_COMMON_A_E_SOURCE_COMPATIBLE_47_PRIME_FOREST_ACCEPTED
run_file erdos1052_two_valuation_budget_equivalence.py \
  e1052-two-budget.log EXACT_TWO_VALUATION_BUDGET_EQUIVALENCE_160_PAIRS_ACCEPTED
echo ALL_THREE_EXACT_RESEARCH_CERTIFICATES_ACCEPTED
echo ORIGINAL_ERDOS1052_H2_UNIFORM_A_UPPER_BOUND_STILL_OPEN
