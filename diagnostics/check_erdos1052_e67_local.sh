#!/usr/bin/env bash
# Independent pinned local validation of the new Erdos1052 e=67
# Lucas/Pratt exclusion. Assumes that 14 earlier supplementary lemmas
# have previously been checked; rebuilds exact upstream parent if needed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
BRANCH=research/erdos1052-h2-odd-exponent-dyadic-20261129
SCRATCH="$FC/Erdos1052SixtySevenExclusion.lean"
LOG="$ROOT/.oma/erdos1052-e67-lean.log"
REPRO="$ROOT/.oma/erdos1052-odd-five-repro.sh"
command -v lake >/dev/null || { echo "lake missing; run tools/oma.sh setup" >&2; exit 2; }

# Reuse and rerun the SHA-pinned and already owner-accepted 14-lemma
# baseline verifier. On Windows copy it as a file, not standard input.
git -C "$ROOT" fetch -q origin "$BRANCH"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/check_erdos1052_odd_five_local.sh" > "$REPRO"
bash "$REPRO" > "$ROOT/.oma/erdos1052-e67-parent.log" 2>&1 || {
  echo "PINNED_PARENT_REVALIDATION_FAILED" >&2
  tail -n 80 "$ROOT/.oma/erdos1052-e67-parent.log" >&2
  exit 1
}
echo "FOURTEEN_PARENT_SUPPLEMENTARY_LEMMAS_ACCEPTED"

git -C "$ROOT" show "FETCH_HEAD:diagnostics/Erdos1052SixtySevenExclusion.lean" > "$SCRATCH"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/erdos1052_e67_pratt_certificate.py" \
  > "$ROOT/.oma/erdos1052-e67-pratt.py"
python3 -I -X utf8 "$ROOT/.oma/erdos1052-e67-pratt.py"

echo "CHECKING_NEW_LUCAS_LEAN_CERTIFICATE"
if ! (cd "$FC" && lake env lean "$SCRATCH") > "$LOG" 2>&1; then
  echo "NEW_E67_LEAN_ERRORS (full log: $LOG):" >&2
  grep -n -B 3 -A 6 'error:' "$LOG" | head -n 130 >&2 || true
  tail -n 60 "$LOG" >&2
  exit 1
fi
if grep -Eq 'error:|sorryAx' "$LOG"; then
  echo "E67_LEAN_ERROR_OR_SORRYAX" >&2
  tail -n 80 "$LOG" >&2
  exit 1
fi
python3 -I -X utf8 - "$LOG" <<'PY_AUDIT'
import re,sys
log=open(sys.argv[1],encoding="utf-8").read()
ns="OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.SixtySevenCertificate."
for name in ["Q_prime", "prime_7717",
             "exclude_odd_multiple_by_two_successors",
             "odd_five_exponent_not_divisible_by_67",
             "unitary_perfect_odd_five_not_divisible_by_67"]:
    match=re.search(r"'"+re.escape(ns+name)+r"' depends on axioms: \[(.*?)\]",log,re.S)
    if match is None:
        raise SystemExit("Missing axiom report for "+name)
    axioms={x.strip() for x in match.group(1).split(",") if x.strip()}
    bad=axioms-{"propext","Classical.choice","Quot.sound"}
    if bad:
        raise SystemExit(f"Nonstandard axiom for {name}: {bad!r}")
print("ERDOS1052_SIXTYSEVEN_LEAN_KERNEL_ACCEPTED")
PY_AUDIT

# A separate exact even-exponent exclusion, relevant to the H2 e=94
# survivor of the old displayed exponent sieve.
SCRATCH_E94="$FC/Erdos1052EvenFiveNinetyFour.lean"
LOG_E94="$ROOT/.oma/erdos1052-e94-lean.log"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/Erdos1052EvenFiveNinetyFour.lean" > "$SCRATCH_E94"
git -C "$ROOT" show "FETCH_HEAD:diagnostics/erdos1052_e94_exact_seed.py" \
  > "$ROOT/.oma/erdos1052-e94-seed.py"
python3 -I -X utf8 "$ROOT/.oma/erdos1052-e94-seed.py"
echo "CHECKING_EVEN_EXPONENT_94"
if ! (cd "$FC" && lake env lean "$SCRATCH_E94") > "$LOG_E94" 2>&1; then
  echo "NEW_E94_LEAN_ERRORS (full log: $LOG_E94):" >&2
  grep -n -B 3 -A 6 'error:' "$LOG_E94" | head -n 120 >&2 || true
  tail -n 60 "$LOG_E94" >&2
  exit 1
fi
if grep -Eq 'error:|sorryAx' "$LOG_E94"; then
  echo "E94_LEAN_ERROR_OR_SORRYAX" >&2
  tail -n 80 "$LOG_E94" >&2
  exit 1
fi
python3 -I -X utf8 - "$LOG_E94" <<'PY_E94_AUDIT'
import re,sys
log=open(sys.argv[1],encoding="utf-8").read()
ns="OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.EvenFiveNinetyFour."
for name in ["odd_prime_square_not_divisor_successor",
             "no_shared_odd_prime_successor",
             "seventeen_not_in_simple_support",
             "exclude_odd_multiple_by_nine_successor",
             "no_odd_multiple_of_94",
             "unitary_perfect_no_odd_multiple_of_94"]:
    match=re.search(r"'"+re.escape(ns+name)+r"' depends on axioms: \[(.*?)\]",log,re.S)
    if match is None:
        raise SystemExit("Missing Lean axiom report for "+name)
    extra={s.strip() for s in match.group(1).split(",") if s.strip()}
    bad=extra-{"propext","Classical.choice","Quot.sound"}
    if bad:
        raise SystemExit(f"Nonstandard axiom for {name}: {bad!r}")
print("ERDOS1052_NINETYFOUR_LEAN_KERNEL_ACCEPTED")
PY_E94_AUDIT
echo "ERDOS1052_BOTH_NEW_EXPONENT_CLASSES_VERIFIED"
