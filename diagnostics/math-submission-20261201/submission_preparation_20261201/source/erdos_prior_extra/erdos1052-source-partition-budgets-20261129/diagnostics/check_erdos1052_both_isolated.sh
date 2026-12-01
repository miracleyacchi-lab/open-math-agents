#!/usr/bin/env bash
# Independently test the even-94 proof and pinned-compatible large-prime
# e=67 certificate. Separate status per target; never report partial
# acceptance as complete H2 proof.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRANCH=research/erdos1052-h2-odd-exponent-dyadic-20261129
mkdir -p "$ROOT/.oma"

git -C "$ROOT" fetch -q origin "$BRANCH" || exit 2
git -C "$ROOT" show "FETCH_HEAD:diagnostics/check_erdos1052_e94_isolated.sh" > "$ROOT/.oma/erdos1052-e94-isolated.sh"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/check_erdos1052_e67_pinned.sh" > "$ROOT/.oma/erdos1052-e67-pinned.sh"

if bash "$ROOT/.oma/erdos1052-e94-isolated.sh" > "$ROOT/.oma/erdos1052-e94-isolated-output.txt" 2>&1; then
  S94=0
  echo E94_ISOLATED_LEAN_ACCEPTED
else
  S94=$?
  echo "E94_ISOLATED_LEAN_FAILED=$S94"
  grep -n -B 2 -A 5 'error:' "$ROOT/.oma/erdos1052-e94-isolated-output.txt" | head -n 80 || true
  tail -n 40 "$ROOT/.oma/erdos1052-e94-isolated-output.txt"
fi

# The large prime Lucas certificate requires additional kernel work.
# Do not lose the successful E94 verdict if its compile fails.
if bash "$ROOT/.oma/erdos1052-e67-pinned.sh" > "$ROOT/.oma/erdos1052-e67-pinned-output.txt" 2>&1; then
  S67=0
  echo E67_PINNED_LUCAS_LEAN_ACCEPTED
else
  S67=$?
  echo "E67_PINNED_LUCAS_LEAN_FAILED=$S67"
  grep -n -B 2 -A 5 'error:' "$ROOT/.oma/erdos1052-e67-pinned-output.txt" | head -n 80 || true
  tail -n 40 "$ROOT/.oma/erdos1052-e67-pinned-output.txt"
fi

echo "RESULT_E94=$S94 RESULT_E67=$S67"
test "$S94" -eq 0 && test "$S67" -eq 0
