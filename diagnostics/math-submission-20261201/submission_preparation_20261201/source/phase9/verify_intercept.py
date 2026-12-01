#!/usr/bin/env python3
"""Build only the new elementary intercept interface against pinned Mathlib."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
from math import isqrt

HERE = Path(__file__).resolve().parent
PIN = '0df444a360eaa60ab8c11dca51a86af692955474'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def run(command, cwd, env):
    p = subprocess.run(command, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mathlib', type=Path, required=True)
    ap.add_argument('--lean-bin', type=Path, required=True)
    args = ap.parse_args()
    env = os.environ.copy()
    env['PATH'] = str(args.lean_bin.resolve()) + os.pathsep + env['PATH']
    mathlib = args.mathlib.resolve()
    code, version = run(['lean', '--version'], mathlib, env)
    assert code == 0 and '4.33.1' in version, version
    code, commit = run(['git', 'rev-parse', 'HEAD'], mathlib, env)
    assert code == 0 and commit.strip() == PIN, commit
    code, lp = run(['lake', 'env', 'printenv', 'LEAN_PATH'], mathlib, env)
    assert code == 0, lp
    env['LEAN_PATH'] = lp.strip()
    source = HERE / 'InterceptSupport.lean'
    output = HERE / 'InterceptSupport.olean'
    output.unlink(missing_ok=True)
    code, log = run(['lean', '--root', str(HERE), str(source), '-o', str(output)], mathlib, env)
    (HERE / 'InterceptSupport.check.log').write_text(log)
    assert code == 0 and 'sorryAx' not in log, log
    assert 'warning:' not in log, log
    reports = []
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        axioms = {a.strip() for a in body.split(',') if a.strip()}
        assert axioms <= ALLOWED, (name, axioms)
        reports.append({'declaration':name,'axioms':sorted(axioms)})
    assert len(reports) == 6
    # One exact arithmetic control illustrates only the local support gap.
    def prime(n):
        return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
    assert all(prime(q) for q in [751,47,3,17])
    assert 751+1 == 16*47 and 47+1 == 16*3 and 3+1 == 4
    assert 751 == 256*3-17 and 17 not in {751,47,3}
    result = {
        'status':'INTERCEPT_FOUR_TERM_INTERFACE_ACCEPTED',
        'lean_version':version.strip(), 'mathlib_commit':commit.strip(),
        'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'fresh_output':True, 'axiom_reports':reports,
        'external_ESS_formalized':False,
        'intercept_support_finiteness_paper_proved':True,
        'scope':'fixed b, complete five-source quotient, unary chain, fixed finite intercept prime support',
        'bounded_L_implies_bounded_K_proved':False,
        'absolute_H2_bound_proved':False,
    }
    (HERE / 'intercept_verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'audited_declarations':len(reports)}))

if __name__ == '__main__':
    main()
