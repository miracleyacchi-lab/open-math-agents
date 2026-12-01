#!/usr/bin/env bash
# Validate exact cutoff-128 mathematical certificates, then the separate
# supplementary pinned Lean candidates (not the full H2 upper bound).
# Safe to run from owner's main checkout: tracked files remain unchanged.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRANCH=research/erdos1052-three-forced-cutoff128-20261129
SCRATCH="$ROOT/.oma"
mkdir -p "$SCRATCH"

git -C "$ROOT" fetch -q origin "$BRANCH"
get() {
  git -C "$ROOT" show "FETCH_HEAD:$1" > "$2"
}

get diagnostics/erdos1052_three_forced_cutoff128.py   "$SCRATCH/erdos1052-three-cutoff128.py"
get diagnostics/erdos1052_even_even_three_predecessor_audit.py   "$SCRATCH/erdos1052-three-even-even.py"
get diagnostics/check_erdos1052_three_support_rigidity_pinned.sh   "$SCRATCH/check-erdos1052-three-rigidity-pinned.sh"

echo "CHECKING_EXACT_HUMAN_VERIFIABLE_CUTOFF_128_CERTIFICATE"
python3 -I -X utf8 "$SCRATCH/erdos1052-three-cutoff128.py"   > "$SCRATCH/erdos1052-three-cutoff128.log" 2>&1 || {
    tail -n 70 "$SCRATCH/erdos1052-three-cutoff128.log" >&2
    exit 1
  }
grep -Fx   'ERDOS1052_THREE_MUST_DIVIDE_SOLE_REPEATED_FIVE_UNITARY_PERFECT_CERTIFICATE_ACCEPTED'   "$SCRATCH/erdos1052-three-cutoff128.log" || {
    echo "THREE_CUTOFF_128_CERTIFICATE_MISSING" >&2
    exit 1
  }

echo "CHECKING_EVEN_EVEN_POSITIVE_AND_NEGATIVE_SOURCE_CONTROLS"
python3 -I -X utf8 "$SCRATCH/erdos1052-three-even-even.py"   > "$SCRATCH/erdos1052-three-even-even.log" 2>&1 || {
    tail -n 70 "$SCRATCH/erdos1052-three-even-even.log" >&2
    exit 1
  }
grep -Fx 'EVEN_EVEN_THREE_PREDECESSOR_ARITHMETIC_CONTROLS_ACCEPTED'   "$SCRATCH/erdos1052-three-even-even.log" || {
    echo "THREE_EVEN_EVEN_ARITHMETIC_AUDIT_MISSING" >&2
    exit 1
  }

echo "CHECKING_SEVEN_SEPARATE_SUPPLEMENTARY_LEAN_CANDIDATES"
if ! bash "$SCRATCH/check-erdos1052-three-rigidity-pinned.sh"       > "$SCRATCH/erdos1052-three-rigidity-kernel-result.txt" 2>&1; then
  echo "THREE_RIGIDITY_LEAN_NOT_ACCEPTED" >&2
  grep -n -A 6 -B 2 -E 'error:|FAILED|Missing Lean|Unexpected axiom'     "$SCRATCH/erdos1052-three-rigidity-kernel-result.txt" | tail -n 90 >&2 || true
  tail -n 40 "$SCRATCH/erdos1052-three-rigidity-kernel-result.txt" >&2
  exit 1
fi
grep -Fx   'ERDOS1052_THREE_SUPPORT_RIGIDITY_SEVEN_LEMMAS_LEAN_KERNEL_ACCEPTED'   "$SCRATCH/erdos1052-three-rigidity-kernel-result.txt" || {
    echo "THREE_RIGIDITY_LEAN_AXIOM_MARKER_MISSING" >&2
    exit 1
  }

echo "ALL_THREE_FORCED_AUXILIARY_VALIDATION_STEPS_ACCEPTED"
echo "H2_UNIFORM_A_UPPER_BOUND_STILL_OPEN"
