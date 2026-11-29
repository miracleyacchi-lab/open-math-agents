#!/usr/bin/env bash
# Submit the independently kernel-accepted 7×9×9 proof chain from the fork
# to upstream when the user's gh CLI has upstream PR-creation permissions.
# Safe default: dry run. Use --apply to create PRs. Does NOT merge anything.
set -euo pipefail

FORK="miracleyacchi-lab/open-math-agents"
UPSTREAM="lefttosolve2/open-math-agents"
OWNER="miracleyacchi-lab"
MODE="${1:-dry-run}"

case "$MODE" in
  dry-run|--apply) ;;
  *) echo "Usage: bash $0 [--apply]" >&2; exit 2 ;;
esac

if ! command -v gh >/dev/null 2>&1; then
  echo "GitHub CLI (gh) is required." >&2; exit 1
fi
gh auth status >/dev/null || { echo "Authenticate with gh auth login." >&2; exit 1; }

parent="$(gh pr view 36794 --repo "$UPSTREAM" --json mergedAt --jq .mergedAt)"
if [[ -z "$parent" || "$parent" == "null" ]]; then
  echo "Parent #36794 is not merged; no dependent submissions are safe." >&2
  exit 1
fi

check_run() {
  local id="$1"
  local verdict
  verdict="$(gh run view "$id" --repo "$FORK" --json conclusion --jq .conclusion)"
  [[ "$verdict" == success ]] || {
    echo "Refusing to submit unverified source: run $id verdict=$verdict" >&2
    exit 1
  }
}

submit_one() {
  local head="$1" title="$2" run="$3" body="$4"
  check_run "$run"
  local old
  old="$(gh pr list --repo "$UPSTREAM" --head "$OWNER:$head" --state all --json number --jq '.[0].number // ""')"
  if [[ -n "$old" ]]; then
    echo "Already submitted: upstream PR #$old for $head"
    return
  fi
  if [[ "$MODE" != "--apply" ]]; then
    echo "DRY RUN: gh pr create --repo $UPSTREAM --base main --head $OWNER:$head --title $title"
    return
  fi
  gh pr create \
    --repo "$UPSTREAM" \
    --base main \
    --head "$OWNER:$head" \
    --title "$title" \
    --body "$body"
}

COMMON="The reduction and each leaf proof retain the exact original 7x9x9 factor arrays and 567 GF(2) target equations. This is a finite result, not a full proof of Friedland's conjecture."

submit_one \
  "oma/Arxiv0805-seven-nine-H1-81-split-20261129" \
  "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H1.R1" \
  46167336899 \
  "Kernel-accepted 162-row to two 81-row reduction. Fork PR #13. Official run: https://github.com/$FORK/actions/runs/46167336899 . $COMMON"

submit_one \
  "oma/Arxiv0805-seven-nine-H2-proof-20261129" \
  "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H2" \
  46164041153 \
  "Kernel-accepted 162-row H2 certificate. Fork PR #10. Official run: https://github.com/$FORK/actions/runs/46164041153 . $COMMON"

submit_one \
  "oma/Arxiv0805-seven-nine-H3-proof-20261129" \
  "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H3" \
  46164047391 \
  "Kernel-accepted 162-row H3 certificate. Fork PR #11. Official run: https://github.com/$FORK/actions/runs/46164047391 . $COMMON"

submit_one \
  "oma/Arxiv0805-seven-nine-H4-rowwise-proof-20261129" \
  "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H4" \
  46163942389 \
  "Kernel-accepted final 81-row H4 certificate. Fork PR #12. Official run: https://github.com/$FORK/actions/runs/46163942389 . $COMMON"

nested="$(gh pr list --repo "$UPSTREAM" \
  --head "$OWNER:oma/Arxiv0805-seven-nine-H1-81-split-20261129" \
  --state merged --json number --jq '.[0].number // ""')"

if [[ -z "$nested" ]]; then
  echo "Skipping H1a/H1b: nested 81+81 reduction must be merged first."
  exit 0
fi

submit_one \
  "oma/Arxiv0805-seven-nine-H1a-81-proof-20261129" \
  "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1" \
  46167431506 \
  "Kernel-accepted H1a, rows 0..80. Fork PR #14. Official run: https://github.com/$FORK/actions/runs/46167431506 . $COMMON"

submit_one \
  "oma/Arxiv0805-seven-nine-H1b-81-proof-20261129" \
  "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2" \
  46167436931 \
  "Kernel-accepted H1b, rows 81..161. Fork PR #15. Official run: https://github.com/$FORK/actions/runs/46167436931 . $COMMON"
