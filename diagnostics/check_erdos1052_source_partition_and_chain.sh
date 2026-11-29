#!/usr/bin/env bash
# Reproduce the exact arithmetic controls and optional Lean auxiliary proofs.
# This never claims to check the original H2 or the full uniform-bound proof.
# Usage: bash diagnostics/check_erdos1052_source_partition_and_chain.sh [--lean]
# For --lean, set OMA_FC to the pinned formal-conjectures checkout below.
set -euo pipefail
E1052_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
E1052_OUT="${E1052_VERIFY_OUT:-$E1052_ROOT/.oma/source-partition-chain}"
E1052_MODE="${1:-}"
if [[ "$E1052_MODE" != "" && "$E1052_MODE" != "--lean" ]]; then
  echo 'Usage: check_erdos1052_source_partition_and_chain.sh [--lean]' >&2
  exit 2
fi
mkdir -p "$E1052_OUT"

python3 -I -X utf8 "$E1052_ROOT/diagnostics/erdos1052_cross_source_transfer.py" \
  > "$E1052_OUT/transfer.log"
python3 -I -X utf8 "$E1052_ROOT/diagnostics/erdos1052_prime_chain_identities.py" \
  > "$E1052_OUT/prime-chain.log"
python3 -I -X utf8 "$E1052_ROOT/diagnostics/erdos1052_single_chain_transfer_search.py" \
  --max-d 8 --include-nodes > "$E1052_OUT/single-chain-D8.jsonl"
python3 -I -X utf8 - "$E1052_OUT/single-chain-D8.jsonl" <<'PY'
import json
import sys
from pathlib import Path
rows = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
assert [r['d'] for r in rows[:-1]] == list(range(1, 9))
assert all(r['complete_tree'] for r in rows[:-1])
assert [(r['d'], r['b'], r['nodes'], r['safe_a_bound_for_transfer_d_single_chain'])
        for r in rows[:-1]] == [
    (1, 2, 3, 9), (2, 4, 2, 8), (3, 6, 1, 8), (4, 9, 1, 12),
    (5, 11, 2, 15), (6, 13, 1, 15), (7, 16, 1, 19), (8, 18, 5, 29)]
endpoints = [(r['d'], x['a'], x['u'], x['chain'])
             for r in rows[:-1] for x in r['sourceA_endpoint_candidates_only']]
assert endpoints == [(1, 2, 1, []), (1, 6, 1, [7, 13])]
assert rows[-1]['all_trees_complete']
assert rows[-1]['total_nodes'] == 16
assert rows[-1]['safe_a_bound_for_d_at_most_max_d_single_chain'] == 29
assert rows[-1]['stronger_sourceA_endpoint_a_bound'] == 6
print('EXACT_TRANSFER_AND_PRIME_CHAIN_ARITHMETIC_CONTROLS_ACCEPTED')
print('SINGLE_CHAIN_D_AT_MOST_8_COMPLETE_TREE_ACCEPTED')
PY

if [[ "$E1052_MODE" == "--lean" ]]; then
  : "${OMA_FC:?Set OMA_FC to the pinned formal-conjectures checkout.}"
  [[ "$(git -C "$OMA_FC" rev-parse HEAD)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
  [[ "$(git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD)" == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
  [[ "$(cat "$OMA_FC/lean-toolchain")" == leanprover/lean4:v4.33.1 ]]
  for E1052_FILE in Erdos1052SourcePartitionAlgebra Erdos1052PrimeChainAffineObstruction Erdos1052FinitePrefixObstruction; do
    (
      cd "$OMA_FC"
      lake env lean "$E1052_ROOT/diagnostics/$E1052_FILE.lean"
    ) > "$E1052_OUT/$E1052_FILE.log" 2>&1 || {
      cat "$E1052_OUT/$E1052_FILE.log" >&2
      exit 1
    }
  done
  python3 -I -X utf8 - "$E1052_OUT" <<'PY'
import re
import sys
from pathlib import Path
root = Path(sys.argv[1])
expected = {
    'Erdos1052SourcePartitionAlgebra': {
        'Erdos1052SourcePartition.augmented_product_gt_one',
        'Erdos1052SourcePartition.transfer_power_band',
        'Erdos1052SourcePartition.transfer_positive',
        'Erdos1052SourcePartition.five_source_budget_at_least_two',
        'Erdos1052SourcePartition.transfer_upper_of_forced_product',
    },
    'Erdos1052PrimeChainAffineObstruction': {
        'Erdos1052PrimeChain.no_increasing_prime_affine_orbit',
    },
    'Erdos1052FinitePrefixObstruction': {
        'Erdos1052FinitePrefix.successor_lt',
        'Erdos1052FinitePrefix.finite_product_ne_transfer',
    },
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for stem, declarations in expected.items():
    log = (root / f'{stem}.log').read_text()
    assert 'sorryAx' not in log and 'error:' not in log
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    assert len(reports) == len(declarations), (stem, reports)
    assert {name for name, _ in reports} == declarations
    for name, axioms in reports:
        used = {s.strip() for s in axioms.split(',') if s.strip()}
        assert used <= allowed, (name, used)
print('LEAN_4_33_1_AUXILIARY_DECLARATIONS_ACCEPTED_ALLOWED_AXIOMS_ONLY')
PY
else
  echo LEAN_AUXILIARY_VERIFICATION_NOT_REQUESTED
fi
echo FULL_SINGLE_CHAIN_UNIFORM_BOUND_HAS_WRITTEN_PROOF_NOT_FULL_LEAN_FORMALIZATION
echo ORIGINAL_ERDOS1052_H2_UNIFORM_A_UPPER_BOUND_STILL_OPEN
