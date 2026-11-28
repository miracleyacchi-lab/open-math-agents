#!/usr/bin/env bash
# 7x9x9: compile seven 81-row certificate slices independently.
# A successful run is a modular Lean check, not yet the upstream one-file verdict.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FC="$ROOT/.oma/formal-conjectures"
RID="Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2"
MODULE="OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2"
SOURCE_REPO="https://github.com/miracleyacchi-lab/open-math-agents.git"
SOURCE_BRANCH="refs/heads/oma/Arxiv0805-square-7-9-seven-slices"
[[ -d "$FC" ]] || { echo "ERROR: missing $FC" >&2; exit 2; }
[[ -s "$ROOT/reductions/$RID.R2.lean" ]] ||
  { echo "ERROR: first verify the local R2 reduction with tools/oma.sh check" >&2; exit 2; }

cd "$ROOT"
git fetch --no-tags "$SOURCE_REPO" "$SOURCE_BRANCH"

# Copy only changed sources; preserving mtimes makes .olean caches resumable.
for name in TensorSevenNineCore TensorSevenNineSlice_{0..6} TensorSevenNineComplete; do
  temp="$(mktemp)"
  if ! git show "FETCH_HEAD:diagnostics/sliced_7_9/$name.lean" > "$temp"; then
    rm -f "$temp"
    echo "ERROR: could not fetch $name" >&2
    exit 2
  fi
  dest="$FC/$name.lean"
  if [[ -s "$dest" ]] && cmp -s "$temp" "$dest"; then
    rm -f "$temp"
  else
    mv -f "$temp" "$dest"
    echo "UPDATED $name"
  fi
done

cd "$FC"
export LEAN_PATH=.
# The R2 module was imported and built by the previously successful
# tools/oma.sh check "$RID.R2" run. Rebuild if necessary.
lake build "$MODULE"

compile () {
  local name="$1"
  local source="$name.lean"
  local object="$name.olean"
  local dependency="$2"
  if [[ -s "$object" && "$object" -nt "$source" && "$object" -nt "$dependency" ]]; then
    echo "CACHED $name"
    return 0
  fi
  rm -f "$object"
  echo "CHECKING $name"
  if ! timeout --signal=TERM --kill-after=5s 480s lake env lean -o "$object" "$source"; then
    rm -f "$object"
    echo "FAILED $name: compiler error or timeout" >&2
    return 1
  fi
  [[ -s "$object" ]] || { echo "FAILED $name: no .olean" >&2; return 1; }
  echo "ACCEPTED $name"
}

# The R2 object is normally stored under Lake's compiled library tree.
# Fall back to the source file if the project's layout differs.
reduction_object=".lake/build/lib/lean/OMAReductions/R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.olean"
if [[ ! -e "$reduction_object" ]]; then
  reduction_object="OMAReductions/R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.lean"
fi
compile TensorSevenNineCore "$reduction_object"
for i in 0 1 2 3 4 5 6; do
  compile "TensorSevenNineSlice_$i" TensorSevenNineCore.olean
  echo "SLICE $((i + 1))/7 ACCEPTED (81 rows)"
done

echo "CHECKING final 567-row theorem and axiom audit"
rm -f TensorSevenNineComplete.olean
if ! timeout --signal=TERM --kill-after=5s 600s lake env lean \
  -o TensorSevenNineComplete.olean TensorSevenNineComplete.lean \
  > TensorSevenNineComplete.audit.log 2>&1; then
  cat TensorSevenNineComplete.audit.log
  rm -f TensorSevenNineComplete.olean
  echo "FAILED final theorem; see TensorSevenNineComplete.audit.log" >&2
  exit 1
fi
cat TensorSevenNineComplete.audit.log
[[ -s TensorSevenNineComplete.olean ]] ||
  { echo "FAILED final theorem: missing .olean" >&2; exit 1; }

python3 -I -X utf8 - <<'PY'
import re
import sys
from pathlib import Path
log = Path("TensorSevenNineComplete.audit.log").read_text(encoding="utf-8")
if re.search(r"(?m)(^|:)\d+:\d+: error:", log):
    sys.exit("FAILED: Lean diagnostic contains an error")
if "'OMA.solution' does not depend on any axioms" in log:
    print("AXIOM_AUDIT_ACCEPTED: no axioms")
    sys.exit(0)
m = re.search(r"'OMA\.solution' depends on axioms: \[(.*?)\]", log, re.S)
if not m:
    sys.exit("FAILED: no OMA.solution axiom report")
axioms = {x.strip() for x in m.group(1).replace("\n", " ").split(",") if x.strip()}
bad = axioms - {"propext", "Classical.choice", "Quot.sound"}
if bad:
    sys.exit(f"FAILED: forbidden Lean axioms {sorted(bad)}")
print("AXIOM_AUDIT_ACCEPTED:", ", ".join(sorted(axioms)))
PY
echo "SEVEN_SLICE_MODULAR_LEAN_ACCEPTED"
echo "Official single-file project checker is still required for upstream submission."
