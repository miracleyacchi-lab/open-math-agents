#!/usr/bin/env bash
# EXPERIMENTAL: memory-bounded and resumable check of 7x9x9 proof components.
# Does not replace the upstream single-file project checker.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PROOF="$ROOT/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.lean"
GENERATOR="$ROOT/diagnostics/make_tensor_seven_nine_modular.py"
FC="$ROOT/.oma/formal-conjectures"

[[ -s "$PROOF" ]] || { echo "Missing $PROOF" >&2; exit 2; }
[[ -s "$GENERATOR" ]] || { echo "Missing $GENERATOR" >&2; exit 2; }
[[ -d "$FC" ]] || { echo "Missing formal-conjectures checkout: $FC" >&2; exit 2; }

python3 -I -X utf8 "$GENERATOR" "$PROOF" "$FC"

cd "$FC"
# Generated .olean files are in the current directory, which may be absent
# from the default Lean library lookup path on Windows.
# Lake adds its Mathlib/workspace library dirs to the supplied search path.
export LEAN_PATH=.
# Core contains the source arrays and generic algebra proofs.
# Each later file imports the compiled core instead of expanding it again.
compile_module() {
  local m="$1"
  local dependency="$2"
  local source="$m.lean" object="$m.olean"
  if [[ -s "$object" && "$object" -nt "$source" && "$object" -nt "$dependency" ]]; then
    printf 'CACHED %s\n' "$m"
    return 0
  fi
  printf 'CHECKING %s\n' "$m"
  # Only cache objects after an actual Lean kernel-checked success.
  rm -f "$object"
  if ! timeout --signal=TERM --kill-after=5s 300s lake env lean -o "$object" "$source"; then
    rm -f "$object"
    echo "FAILED: $m (Lean error or timeout)" >&2
    return 1
  fi
  [[ -s "$object" ]] || { echo "No olean emitted for $m" >&2; return 1; }
  printf 'ACCEPTED %s\n' "$m"
}

compile_module TensorSevenNineCore TensorSevenNineCore.lean
count=0
for i in 0 1 2 3 4 5 6; do
  for j in 0 1 2 3 4 5 6 7 8; do
    compile_module "TensorSevenNineChunk_${i}_${j}" TensorSevenNineCore.olean
    count=$((count+1))
    printf 'CHUNK %s/63 VERIFIED\n' "$count"
  done
done
printf 'CHECKING TensorSevenNineComplete (imports 63 verified chunks)\n'
rm -f TensorSevenNineComplete.olean
if ! timeout --signal=TERM --kill-after=5s 600s lake env lean -o TensorSevenNineComplete.olean TensorSevenNineComplete.lean > TensorSevenNineComplete.audit.log 2>&1; then
  cat TensorSevenNineComplete.audit.log
  rm -f TensorSevenNineComplete.olean
  echo "FAILED: proof linker or axiom audit" >&2
  exit 1
fi
cat TensorSevenNineComplete.audit.log
[[ -s TensorSevenNineComplete.olean ]] || { echo "FAILED: final .olean missing" >&2; exit 1; }

# Successful elaboration does not exclude extra axioms; independently audit them.
python3 -I -X utf8 - <<'PY'
from pathlib import Path
import re
import sys

log = Path("TensorSevenNineComplete.audit.log").read_text(encoding="utf-8")
if re.search(r"(?m)(^|:)\d+:\d+: error:", log):
    sys.exit("FAILED: Lean reported compiler errors")
if "'OMA.solution' does not depend on any axioms" in log:
    print("AXIOM_AUDIT_ACCEPTED: none")
    sys.exit(0)
match = re.search(r"'OMA\.solution' depends on axioms: \[(.*?)\]", log, re.S)
if not match:
    sys.exit("FAILED: no OMA.solution axiom report")
actual = {a.strip() for a in match.group(1).replace("\n", " ").split(",") if a.strip()}
bad = actual - {"propext", "Classical.choice", "Quot.sound"}
if bad:
    sys.exit(f"FAILED: forbidden axioms {sorted(bad)}")
print("AXIOM_AUDIT_ACCEPTED:", ", ".join(sorted(actual)))
PY
printf 'ACCEPTED TensorSevenNineComplete\n'
printf '%s\n' 'ALL 63 CHUNKS AND LINKED OMA.solution KERNEL-CHECKED'
printf '%s\n' 'Modular diagnostic only; official single-file proof still needs project checker.'
