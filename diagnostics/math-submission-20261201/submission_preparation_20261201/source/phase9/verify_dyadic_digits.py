#!/usr/bin/env python3
"""Compile the exact Lean identities and check off-by-one conventions.

The finite checks are regression checks, not evidence that prime chains
exist or that the external digit-change theorem has been formalized.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
LEAN_BIN = Path('/tmp/erdos1052-runtime/lean-4.33.1-linux/bin')
MATHLIB = Path('/workspace/scratch/ad552cdbcb96/mathlib')


def one_runs(x: int) -> int:
    if x == 0:
        return 0
    return bin(x)[2:].count('01') + 1


def digit_changes(x: int, base: int) -> int:
    digits: list[int] = []
    while x:
        digits.append(x % base)
        x //= base
    return sum(a != b for a, b in zip(digits, digits[1:]))


def path(q: int) -> tuple[list[int], int]:
    assert q >= 3 and q % 2 == 1
    hs: list[int] = []
    while q & (q + 1):
        h = ((q + 1) & -(q + 1)).bit_length() - 1
        child = (q + 1) >> h
        assert 3 <= child < q and child % 2 == 1
        hs.append(h)
        q = child
    return hs, (q + 1).bit_length() - 1


def check_path(q: int) -> None:
    hs, r = path(q)
    positions = [0]
    for h in hs:
        positions.append(positions[-1] + h)
    H, R, n = sum(hs), sum(hs) + r, len(hs)
    beta = sum(1 << s for s in positions[:-1])
    defect = (1 << R) - q
    K = sum(h >= 2 for h in hs)
    assert q + beta == (1 << H) * ((1 << r) - 1)
    assert beta < (1 << H)
    assert (1 << (R - 1)) < q < (1 << R)
    assert R == q.bit_length()
    assert defect == sum(1 << s for s in positions)
    assert [s for s in range(R) if (defect >> s) & 1] == positions
    assert defect.bit_count() == n + 1
    assert n == R - q.bit_count()
    assert K == one_runs(defect) - 1
    assert K == one_runs(q) - (2 if q % 4 == 1 else 1)


def signed_binary_runs(q: int) -> list[tuple[int, int]]:
    """Return (sign, exponent) for the endpoints of every one-run."""
    terms: list[tuple[int, int]] = []
    i = 0
    while q >> i:
        if not ((q >> i) & 1):
            i += 1
            continue
        low = i
        while (q >> i) & 1:
            i += 1
        terms.extend([(1, i), (-1, low)])
    assert sum(sign * (1 << a) for sign, a in terms) == q
    return terms


def main() -> None:
    counts: dict[str, int] = {}
    for q in range(3, 4096, 2):
        check_path(q)
    counts['odd_integer_path_checks'] = 2047

    single_power_cases = 0
    for x in range(1024):
        for a in range(11):
            power = 1 << a
            assert one_runs(x + power) <= one_runs(x) + 1
            single_power_cases += 1
            if x >= power:
                assert one_runs(x - power) <= one_runs(x) + 1
                single_power_cases += 1
    counts['single_power_carry_or_borrow_checks'] = single_power_cases

    quotient_cases = 0
    for b, k in [(1, 2), (2, 3), (4, 5)]:
        D = 5**b + 1
        assert D.bit_count() == k
        d_positions = [a for a in range(D.bit_length()) if (D >> a) & 1]
        for p in range(3, 32, 2):
            e = b * p
            N = 5**e + 1
            assert N % D == 0 and N > 32
            Q = N // D
            assert Q % 4 == 1
            check_path(Q)
            hs, _ = path(Q)
            K = sum(h >= 2 for h in hs)
            signed = signed_binary_runs(Q)
            multiplied = [(sign, exponent + a)
                          for sign, exponent in signed for a in d_positions]
            assert len(multiplied) == 2 * k * (K + 2)
            assert sum(sign * (1 << a) for sign, a in multiplied) == N
            assert digit_changes(N, 2) <= 4 * k * (K + 2) - 1
            assert digit_changes(N, 5) == 2
            quotient_cases += 1
    counts['full_quotient_exact_checks'] = quotient_cases

    terminal_cases = 0
    for r in range(1, 8):
        for u in range(1, 9):
            for hs in [[], [1], [1, 3], [2, 1, 5]]:
                q = (1 << r) * 5**u - 1
                for h in reversed(hs):
                    q = (1 << h) * q - 1
                all_hs, _ = path(q)
                five_hs, _ = path(5**u)
                assert sum(h >= 2 for h in all_hs) == (
                    sum(h >= 2 for h in hs) + (r >= 2)
                    + sum(h >= 2 for h in five_hs))
                terminal_cases += 1
    counts['mixed_terminal_additivity_checks'] = terminal_cases

    env = os.environ.copy()
    env['PATH'] = str(LEAN_BIN) + ':' + env['PATH']
    env['LEAN_PATH'] = subprocess.check_output(
        [str(LEAN_BIN / 'lake'), 'env', 'printenv', 'LEAN_PATH'],
        cwd=MATHLIB, env=env, text=True).strip()
    proc = subprocess.run(
        [str(LEAN_BIN / 'lean'), '--root', str(HERE),
         str(HERE / 'DyadicChainDigits.lean'), '-o',
         str(HERE / 'DyadicChainDigits.olean')],
        env=env, capture_output=True, text=True)
    output = proc.stdout + proc.stderr
    (HERE / 'DyadicChainDigits.check.log').write_text(output)
    assert proc.returncode == 0, output
    assert 'sorryAx' not in output and 'error:' not in output
    assert 'warning:' not in output, output
    audited = output.count('depends on axioms:')
    assert audited == 11, audited
    payload = {
        'lean_version': subprocess.check_output(
            [str(LEAN_BIN / 'lean'), '--version'], text=True).strip(),
        'lean_file': 'DyadicChainDigits.lean',
        'lean_exit_code': proc.returncode,
        'axiom_reports': audited,
        'no_sorryAx': True,
        'no_errors_or_warnings': True,
        'finite_regression_checks': counts,
        'formalized': [
            'Every internal successor equation retained by Path',
            'Affine identity and strict intercept bound',
            'Strictly increasing cumulative exponent list',
            'Exact Nat.bitIndices of binary defect',
            'Exception count equals nonconsecutive bit-index gaps',
        ],
        'paper_only': [
            'Canonical binary length R, using terminal exponent r>=2',
            'Zero-bit and zero-run formulas for Q',
            'Carry and borrow bound for signed powers of two',
            'Effective digit-change theorem and reset lower bound',
            'Mixed terminal arithmetic-tail additivity',
        ],
        'not_claimed': [
            'Primality of the deterministic arithmetic path',
            'Source disjointness from binary structure alone',
            'A bound on K from bounded leaves',
            'Exclusion of all complete quotient prime chains',
        ],
        'sha256': {
            name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in ['DyadicChainDigits.lean', 'DYADIC_CHAIN_DIGITS.md',
                         'verify_dyadic_digits.py', 'DyadicChainDigits.check.log']
        },
    }
    (HERE / 'dyadic_digit_verification.json').write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps(payload, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
