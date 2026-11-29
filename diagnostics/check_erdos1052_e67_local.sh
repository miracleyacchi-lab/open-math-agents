#!/usr/bin/env bash
# Compatibility entrypoint for older instructions.
# The project pins Mathlib v4.33.1, which does not contain
# Mathlib.Tactic.Primality or core Nat.powMod. Instead of the obsolete
# large-prime tactic import, run isolated e=94 and compatible e=67
# finite Lucas/Pratt certificate checks. Results are reported
# independently; H2 itself remains unproved.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BRANCH=research/erdos1052-h2-odd-exponent-dyadic-20261129
mkdir -p "$ROOT/.oma"
git -C "$ROOT" fetch -q origin "$BRANCH"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/check_erdos1052_both_isolated.sh" \
  > "$ROOT/.oma/check-erdos1052-both-pinned.sh"
exec bash "$ROOT/.oma/check-erdos1052-both-pinned.sh"
