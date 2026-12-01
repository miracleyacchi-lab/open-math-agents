#!/usr/bin/env bash
# Compile the new 67-exclusion against the OFFICIAL pinned Mathlib 4.33.1.
# Generate a kernel-computable radix-16 Lucas/Pratt checker rather than
# importing the Mathlib.Tactic.Primality module absent at this pin.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
BRANCH=research/erdos1052-h2-odd-exponent-dyadic-20261129
LOG="$ROOT/.oma/erdos1052-e67-pinned-lean.log"
SCRATCH="$FC/Erdos1052SixtySevenPinned.lean"
mkdir -p "$ROOT/.oma"
command -v lake >/dev/null || { echo "lake missing; run tools/oma.sh setup" >&2; exit 2; }

git -C "$ROOT" fetch -q origin "$BRANCH"
get() { git -C "$ROOT" show "FETCH_HEAD:$1" > "$2"; }

BASE="$ROOT/.oma/check-erdos1052-e67-parent.sh"
get diagnostics/check_erdos1052_odd_five_local.sh "$BASE"
if ! bash "$BASE" > "$ROOT/.oma/erdos1052-e67-parent.log" 2>&1; then
  echo PINNED_PARENT_OR_FOURTEEN_LEMMAS_FAILED >&2
  tail -n 65 "$ROOT/.oma/erdos1052-e67-parent.log" >&2
  exit 1
fi
echo FOURTEEN_SUPPLEMENTARY_LEMMAS_KERNEL_ACCEPTED

get diagnostics/erdos1052_e67_pratt_certificate.py "$ROOT/.oma/erdos1052-e67-pratt.py"
get diagnostics/Erdos1052SixtySevenExclusion.lean "$ROOT/.oma/erdos1052-e67-original.lean"
get diagnostics/generate_erdos1052_e67_pinned.py "$ROOT/.oma/erdos1052-e67-generator.py"
python3 -I -X utf8 "$ROOT/.oma/erdos1052-e67-pratt.py"
python3 -I -X utf8 "$ROOT/.oma/erdos1052-e67-generator.py" \
 "$ROOT/.oma/erdos1052-e67-pratt.py" \
 "$ROOT/.oma/erdos1052-e67-original.lean" "$SCRATCH"

echo COMPILING_OLD_PIN_LUCAS_CERTIFICATE
if ! (cd "$FC" && timeout 1200 lake env lean "$SCRATCH") > "$LOG" 2>&1; then
  echo E67_OLD_PIN_LEAN_ERRORS >&2
  grep -n -B 2 -A 5 "error:" "$LOG" | head -n 120 >&2 || true
  tail -n 45 "$LOG" >&2
  exit 1
fi
if grep -Eq "error:|sorryAx" "$LOG"; then
  echo E67_LEAN_ERROR_OR_SORRYAX >&2
  tail -n 60 "$LOG" >&2
  exit 1
fi
python3 -I -X utf8 - "$LOG" <<'PY'
import re,sys
s=open(sys.argv[1],encoding="utf-8").read()
base="OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3."
q="11293772630057337854244300009061892827351888021"
names=[
  base+"PrimePratt.prime_"+q,
  base+"SixtySevenCertificate.Q_prime",
  base+"SixtySevenCertificate.prime_7717",
  base+"SixtySevenCertificate.exclude_odd_multiple_by_two_successors",
  base+"SixtySevenCertificate.odd_five_exponent_not_divisible_by_67",
  base+"SixtySevenCertificate.unitary_perfect_odd_five_not_divisible_by_67"
]
for name in names:
    m=re.search("'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]",s,re.S)
    if not m:raise SystemExit("MISSING_AXIOM_REPORT "+name)
    axioms={x.strip() for x in m.group(1).split(",") if x.strip()}
    bad=axioms-{"propext","Classical.choice","Quot.sound"}
    if bad:raise SystemExit("UNEXPECTED_AXIOM "+name+" "+str(bad))
print("ERDOS1052_SIXTYSEVEN_PINNED_LUCAS_KERNEL_ACCEPTED")
PY
