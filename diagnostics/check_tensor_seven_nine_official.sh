#!/usr/bin/env bash
# Re-check the locally verified, self-contained 7x9x9 Lean certificate using
# the pinned formal-conjectures checkout and the official OMA checker.
# Usage: from the open-math-agents repository root:
#   bash .oma/formal-conjectures/check_tensor_seven_nine_official.sh [--push]
# --push commits ONLY the proof file to the existing draft PR branch after
# BOTH official lint and checker accept. No force push is used.
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--push" ) ]]; then
  echo 'Usage: bash check_tensor_seven_nine_official.sh [--push]' >&2
  exit 2
fi
DO_PUSH=0
if [[ ${1:-} == --push ]]; then DO_PUSH=1; fi
ROOT=$(git rev-parse --show-toplevel)
FC="$ROOT/.oma/formal-conjectures"
SOURCE="$FC/TensorSevenNineStandalone.lean"
PROOF='proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.lean'
BRANCH='oma/Arxiv0805-square-7-9-proof'
[[ -s "$SOURCE" ]] || { echo "Missing $SOURCE" >&2; exit 2; }

REMOTE=$(git -C "$ROOT" remote get-url origin)
case "$REMOTE" in
  *miracleyacchi-lab/open-math-agents*) ;;
  *) echo "Unexpected origin: $REMOTE; refusing to push/check other repository" >&2; exit 2 ;;
esac

cd "$ROOT"
git fetch origin "$BRANCH"
if [[ -n "${OMA_SEVEN_NINE_WT:-}" ]]; then
  WT=$(cd "$OMA_SEVEN_NINE_WT" && pwd)
  expected=$(git rev-parse "origin/$BRANCH")
  actual=$(git -C "$WT" rev-parse HEAD)
  if [[ "$actual" != "$expected" ]]; then
    echo "Existing worktree head does not match current PR branch; refusing to reuse" >&2
    exit 2
  fi
  if [[ -n "$(git -C "$WT" diff --cached --name-only)" ]]; then
    echo "Existing worktree has staged changes; refusing to reuse" >&2
    exit 2
  fi
  echo "REUSING_WORKTREE=$WT"
else
  WT="$ROOT/../oma-seven-nine-official-$(date +%Y%m%d%H%M%S)-$$"
  git worktree add --detach "$WT" "origin/$BRANCH"
fi
cp "$SOURCE" "$WT/$PROOF"
cd "$WT"

echo '=== OFFICIAL LINT ==='
python3 -I tools/lint.py "$PROOF" data/catalog.json | tee lint_seven_nine.json

echo '=== GIT BASH / WINDOWS PYTHON UTF-8 PATH COMPATIBILITY ==='
# tools/check.sh builds a Python expression containing a POSIX /c/... path.
# Native Windows Python does NOT translate paths embedded inside -c source.
# Use a relative path AND explicit UTF-8 (native Windows Python defaults to CP932).
# The pinned checkout comparison and every other official check remain intact.
python3 -I - <<'PY_COMPAT'
from pathlib import Path
import sys

p = Path("tools/check.sh")
lines = p.read_text(encoding="utf-8").splitlines(keepends=True)
replacement = '''WANT="$(python3 -I -c 'import json;print(json.load(open("data/catalog.json", encoding="utf-8"))["meta"]["upstreamCommit"])')"\n'''
matches = [i for i, line in enumerate(lines)
           if line.startswith('WANT="$(python3 -I -c ')
           and 'upstreamCommit' in line]
if len(matches) != 1:
    sys.exit("Unexpected official check.sh layout: cannot safely apply path compatibility fix")
i = matches[0]
if lines[i] != replacement:
    lines[i] = replacement
    p.write_text("".join(lines), encoding="utf-8")
print("CHECKER_CATALOG_PATH_COMPATIBLE")
PY_COMPAT

echo '=== OFFICIAL CHECKER ==='
# Do not create a fresh checkout or assume the current source checkout matches
# the catalog's pinned formal-conjectures commit: check.sh audits that itself.
export OMA_FC="$FC"
if ! bash tools/check.sh "$PROOF" verdict_seven_nine.json; then
  if [[ -f verdict_seven_nine.json ]]; then cat verdict_seven_nine.json; fi
  echo 'OFFICIAL_CHECK_FAILED; proof was NOT pushed' >&2
  exit 1
fi
python3 -I - verdict_seven_nine.json <<'PY'
import json, sys
with open(sys.argv[1], encoding='utf-8') as f:
    d = json.load(f)
print('VERDICT:', d.get('verdict'))
print('REASON:', d.get('reason'))
print('LOG_TAIL:')
print((d.get('log') or '')[-1200:])
if d.get('verdict') != 'accepted':
    sys.exit('No accepted verdict: refusing to push')
PY

echo 'OFFICIAL_CHECK_ACCEPTED'
echo "WORKTREE=$WT"
if (( ! DO_PUSH )); then
  echo 'Proof is checked locally; rerun with --push to update the draft PR.'
  exit 0
fi

git add -- "$PROOF"
if git diff --cached --quiet; then
  echo 'Proof already identical to PR branch; no commit needed.'
  exit 0
fi
CHANGED=$(git diff --cached --name-only)
if [[ "$CHANGED" != "$PROOF" ]]; then
  echo "Unexpected changed paths: $CHANGED" >&2
  exit 1
fi
git commit -m 'proof: replace 7x9x9 tensor certificate with locally verified standalone Lean proof'
# This intentionally fails closed if other agents have advanced the PR branch.
git push origin "HEAD:refs/heads/$BRANCH"
echo "PUSHED_OFFICIAL_ACCEPTED_PROOF: $BRANCH"
echo 'The PR must remain draft until its parent reduction is merged and upstream CI accepts it.'
