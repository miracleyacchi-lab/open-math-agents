#!/usr/bin/env bash
# Reproduce the new Erdos1052 odd-five-exponent lemma in the exact pinned
# Formal Conjectures Lean environment on the owner's Git Bash machine.
# Only writes below .oma/; does not alter tracked files/main/PRs.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
PIN=15c071194752bed19a2d0daaf555ea7fa0ee2b6d
BRANCH=research/erdos1052-local-support-residue-20261129
SRC=diagnostics/Erdos1052OddFiveTwoAdic.lean
TARGET="$FC/Erdos1052OddFiveTwoAdic.lean"
UPSTREAM="$ROOT/.oma/erdos1052-upstream-pinned"
LOG="$ROOT/.oma/erdos1052-odd-five-kernel.log"

[ -d "$FC/.git" ] || {
  echo "Formal Conjectures checkout missing. Run: tools/oma.sh setup" >&2
  exit 2
}
WANT="$(python3 -I -X utf8 -c 'import json,sys;print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$ROOT/data/catalog.json")"
HAVE="$(git -C "$FC" rev-parse HEAD)"
[ "$WANT" = "$HAVE" ] || {
  echo "Pinned Formal Conjectures mismatch: expected $WANT; have $HAVE. Run tools/oma.sh setup." >&2
  exit 2
}
command -v lake >/dev/null || { echo "lake not in PATH: run tools/oma.sh setup" >&2; exit 2; }
git -C "$ROOT" fetch -q origin "$BRANCH"
git -C "$ROOT" show "FETCH_HEAD:$SRC" > "$TARGET"
mkdir -p "$UPSTREAM" "$FC/OMAReductions"
if ! git -C "$UPSTREAM" rev-parse --git-dir >/dev/null 2>&1; then
  git -C "$UPSTREAM" init -q
  git -C "$UPSTREAM" remote add origin https://github.com/lefttosolve2/open-math-agents
fi
if ! git -C "$UPSTREAM" cat-file -e "$PIN^{commit}" 2>/dev/null; then
  git -C "$UPSTREAM" fetch -q --depth 1 origin "$PIN"
fi

python3 -I -X utf8 - "$UPSTREAM" "$PIN" "$FC/OMAReductions" <<'PY_DEPENDENCIES'
from pathlib import Path
import re, subprocess,sys
origin,sha,out=Path(sys.argv[1]),sys.argv[2],Path(sys.argv[3])
prefix='R_Erdos1052_erdos_1052'
initial=prefix+'_R1_H2_R1_H1_R1_H2_R1_H3_R3'
seen=set()
def install(mod):
    if mod in seen:return
    if not mod.startswith(prefix):
        raise RuntimeError('Unsupported imported reduction module: '+mod)
    seen.add(mod)
    tail=mod[len(prefix):].lstrip('_')
    src='reductions/Erdos1052.erdos_1052'+('.'+tail.replace('_','.') if tail else '')+'.lean'
    # Read canonical immutable Git bytes, not Windows text-mode re-encoded
    # stdin.  Python's subprocess text-mode stdin can introduce CRLF
    # when hashing, although the original upstream blob is unchanged.
    real_blob=subprocess.check_output(
        ['git','-C',str(origin),'rev-parse',sha+':'+src],
        text=True).strip()
    content_bytes=subprocess.check_output(
        ['git','-C',str(origin),'show',sha+':'+src])
    content=content_bytes.decode('utf-8')
    if mod==initial:
        expected='bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8'
        if real_blob != expected:
            raise RuntimeError(
                f'Exact pinned H2 parent SHA mismatch: {real_blob}; expected {expected}')
        print('PINNED_PARENT_BLOB_VERIFIED',real_blob,flush=True)
    # The Lean source is written byte-for-byte as the upstream Git blob.
    (out/(mod+'.lean')).write_bytes(content_bytes)
    for dep in re.findall(r'^import\s+OMAReductions\.(R_[A-Za-z0-9_]+)',content,re.M):
        install(dep)
install(initial)
print('UPSTREAM_PARENTS_COPIED',len(seen))
PY_DEPENDENCIES

grep -q 'name = "OMAReductions"' "$FC/lakefile.toml" || printf '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n' >> "$FC/lakefile.toml"
# Capture verbose parent copyright/unused-variable warnings in a
# dedicated log; they do not count as proof failures.
BUILD_LOG="$ROOT/.oma/erdos1052-parent-build.log"
echo "BUILDING_EXACT_UPSTREAM_PARENT"
if ! (cd "$FC" &&
    lake build OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
  ) > "$BUILD_LOG" 2>&1; then
  echo "PARENT_BUILD_FAILED; diagnostic tail:" >&2
  tail -n 100 "$BUILD_LOG" >&2
  exit 1
fi
echo "PARENT_BUILD_ACCEPTED"

# The scratch file is not a submission to the official H2 theorem; it
# tests the supplementary lemmas only.
echo "CHECKING_NEW_LEAN_LEMMAS"
if ! (cd "$FC" && lake env lean "$TARGET") > "$LOG" 2>&1; then
  echo "NEW_LEAN_LEMMA_ERRORS (the full log is $LOG):" >&2
  grep -n -A 7 -B 3 'error:' "$LOG" | head -n 160 >&2 || true
  tail -n 100 "$LOG" >&2
  exit 1
fi
if grep -Eq '(error:|sorryAx)' "$LOG"; then
  echo "NEW_LEAN_LEMMA_HAS_ERROR_OR_SORRYAX; diagnostic tail:" >&2
  tail -n 100 "$LOG" >&2
  exit 1
fi
python3 -I -X utf8 - "$LOG" <<'PY_AUDIT'
import re,sys
log=open(sys.argv[1],encoding='utf-8').read()
ns='OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.OddFiveTwoAdic.'
names=['exclude_two_exponent_odd_multiple','not_ten_times_odd',
       'not_fourteen_times_odd','odd_five_exponent_forces_vtwo_mod_four',
       'unitary_perfect_odd_five_forces_vtwo_mod_four',
       'support_closed_under_prime_successors',
       'no_bad_successor_prime_of_odd_five',
       'exclude_odd_five_multiple_of_seed',
       'odd_five_exponent_not_divisible_by_43',
       'odd_five_exponent_not_divisible_by_11',
       'odd_five_exponent_not_divisible_by_61',
       'exclude_odd_two_multiple_of_seed',
       'odd_five_exponent_excludes_eighteen_times_odd',
       'odd_five_exponent_excludes_thirtyeight_times_odd',
       'no_support_prime_mod_eight_three_without_five',
       'support_prime_mod_eight_three_forces_five',
       'odd_five_exponent_not_divisible_by_271',
       'odd_five_exponent_not_divisible_by_283',
       'no_shared_successor_odd_prime',
       'no_prime_successor_triangle',
       'exclude_odd_multiple_five_by_triangle',
       'no_odd_multiple_of_68',
       'no_odd_multiple_of_86',
       'no_odd_multiple_of_379',
       'exclude_odd_multiple_two_by_triangle',
       'no_odd_multiple_two_of_34',
       'no_odd_multiple_two_of_86',
       'no_odd_multiple_two_of_758']
for name in names:
    match=re.search(r"'"+re.escape(ns+name)+r"' depends on axioms: \[(.*?)\]",log,re.S)
    if match is None:
        raise SystemExit("Missing Lean axiom report: "+name)
    axioms={x.strip() for x in match.group(1).split(',') if x.strip()}
    if axioms-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit("Unexpected axiom in "+name+": "+repr(axioms))
print('ERDOS1052_TWENTYEIGHT_SUPPLEMENTARY_LEMMAS_LEAN_KERNEL_ACCEPTED')
PY_AUDIT
