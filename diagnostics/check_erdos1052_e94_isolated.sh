#!/usr/bin/env bash
# Isolated pinned Lean verification of the parity-independent e=94
# exclusion. Does NOT attempt the Q=(5^67+1)/6 47-digit prime proof.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
BRANCH="research/erdos1052-h2-odd-exponent-dyadic-20261129"
LOG="$ROOT/.oma/erdos1052-e94-lean.log"
SCRATCH="$FC/Erdos1052EvenFiveNinetyFour.lean"
BASE="$ROOT/.oma/check-erdos1052-e94-parent.sh"
mkdir -p "$ROOT/.oma"
command -v lake >/dev/null || { echo "lake missing; run tools/oma.sh setup" >&2; exit 2; }
git -C "$ROOT" fetch -q origin "$BRANCH"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/check_erdos1052_odd_five_local.sh" > "$BASE"
if ! bash "$BASE" > "$ROOT/.oma/erdos1052-e94-parent.log" 2>&1; then
  echo "PINNED_PARENT_OR_FOURTEEN_LEMMAS_FAILED" >&2
  tail -n 70 "$ROOT/.oma/erdos1052-e94-parent.log" >&2
  exit 1
fi
echo "FOURTEEN_SUPPLEMENTARY_LEMMAS_KERNEL_ACCEPTED"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/erdos1052_e94_exact_seed.py" > "$ROOT/.oma/erdos1052-e94-seed.py"
python3 -I -X utf8 "$ROOT/.oma/erdos1052-e94-seed.py"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/Erdos1052EvenFiveNinetyFour.lean" > "$SCRATCH"
echo "CHECKING_E94_IN_PINNED_LEAN"
if ! (cd "$FC" && timeout 600 lake env lean "$SCRATCH") > "$LOG" 2>&1; then
  echo "E94_LEAN_ERRORS" >&2
  grep -n -B 3 -A 7 'error:' "$LOG" | head -n 160 >&2 || true
  tail -n 60 "$LOG" >&2
  exit 1
fi
if grep -E 'error:|sorryAx' "$LOG"; then
  echo "E94_ERROR_OR_SORRYAX" >&2
  exit 1
fi
python3 -I -X utf8 - "$LOG" <<'PY'
import re,sys
s=open(sys.argv[1],encoding="utf-8").read()
prefix="OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.EvenFiveNinetyFour."
names=["odd_prime_square_not_divisor_successor",
       "no_shared_odd_prime_successor",
       "seventeen_not_in_simple_support",
       "exclude_odd_multiple_by_nine_successor",
       "no_odd_multiple_of_94",
       "unitary_perfect_no_odd_multiple_of_94"]
for name in names:
    m=re.search("'"+re.escape(prefix+name)+r"' depends on axioms: \[(.*?)\]",s,re.S)
    if not m:raise SystemExit("MISSING_AXIOM_REPORT "+name)
    axioms={x.strip() for x in m.group(1).split(",") if x.strip()}
    bad=axioms-{"propext","Classical.choice","Quot.sound"}
    if bad:raise SystemExit("FORBIDDEN_AXIUM "+name+" "+str(bad))
print("ERDOS1052_E94_SIX_LEMMAS_KERNEL_ACCEPTED")
PY
