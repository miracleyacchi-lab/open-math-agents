#!/usr/bin/env python3
"""Exact finite sanity checks for the elementary prime-ray theorem.

The unrestricted result is proved in SMOOTH_PRIME_RAY_IRRATIONALITY.md.
This program does not test the existence of an infinite prime ray.
"""
import hashlib
import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path


def valuation(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def smooth_part(n, primes):
    return prod(p ** valuation(n, p) for p in primes)


def smooth_numbers(primes, cap):
    result = {1}
    for p in primes:
        old = list(result)
        for n in old:
            n *= p
            while n <= cap:
                result.add(n)
                n *= p
    return sorted(n for n in result if 2 <= n <= cap)


def inverse_checks(max_d=400):
    rows = []
    for primes in [(2,), (2, 5), (2, 3, 5), (3, 7)]:
        modulus = prod(primes)
        total_states = total_edges = 0
        for d in range(1, max_d + 1):
            states = [z for z in range(1, d + 1) if gcd(z, modulus) == 1]
            total_states += len(states)
            multipliers = smooth_numbers(primes, 2 * d)
            incoming = {}
            for z in states:
                for m in multipliers:
                    w = m * z - d
                    if w > d:
                        break
                    if w < 1 or gcd(w, modulus) != 1:
                        continue
                    assert w not in incoming, (primes, d, w, incoming.get(w), (z, m))
                    incoming[w] = (z, m)
                    recovered_m = smooth_part(w + d, primes)
                    assert recovered_m == m
                    assert (w + d) // recovered_m == z
            # An independent target-first construction recovers precisely the same edges.
            recovered = {}
            for w in states:
                m = smooth_part(w + d, primes)
                z = (w + d) // m
                if m >= 2 and 1 <= z <= d:
                    assert gcd(z, modulus) == 1
                    recovered[w] = (z, m)
            assert incoming == recovered
            total_edges += len(incoming)
        rows.append({'primes': primes, 'max_denominator': max_d,
                     'states': total_states, 'edges': total_edges})
    return rows


def periodic_normalization_check():
    # A deliberately composite integer chain, not a purported infinite prime chain.
    # Prefix [8,50], then [2,20] forever. The first successor is 247=13*19.
    p0 = 31
    prefix = [8, 50]
    period = [2, 20]
    period_product = prod(period)
    a = 1
    period_sum = Fraction(0)
    for m in period:
        a *= m
        period_sum += Fraction(1, a)
    period_tail = period_sum / (1 - Fraction(1, period_product))
    a = 1
    initial_sum = Fraction(0)
    for m in prefix:
        a *= m
        initial_sum += Fraction(1, a)
    q = Fraction(p0) - initial_sum - period_tail / a
    assert q == Fraction(16053, 520)
    c, d = q.numerator, q.denominator
    primes = (2, 5)
    g = smooth_part(d, primes)
    reduced_d = d // g
    assert g == 40 and reduced_d == 13
    p, a = p0, 1
    states = []
    multipliers = prefix + period * 10
    for index, m in enumerate(multipliers, start=1):
        p = m * p - 1
        a *= m
        raw = d * p - c * a
        assert 1 <= raw <= d
        assert m <= 2 * d
        if index >= 2:
            assert a % g == 0 and (a // g) % 10 == 0
            assert raw % g == 0
            z = raw // g
            assert 1 <= z <= reduced_d and gcd(z, 10) == 1
            if states:
                assert z == m * states[-1] - reduced_d
                assert smooth_part(z + reduced_d, primes) == m
            states.append(z)
    assert states == [7, 1] * 10 + [7]
    return {'hypothetical_rational': str(q), 'original_denominator': d,
            'stripped_factor': g, 'reduced_denominator': reduced_d,
            'states': states, 'first_successor': 247,
            'first_successor_factorization': [13, 19],
            'is_prime_ray_example': False}


def main():
    result = {'status': 'EXACT_REVERSE_UNIQUENESS_SANITY_CHECKS_PASSED',
              'scope': 'Finite integer checks only; unrestricted theorem is a paper proof.',
              'inverse_checks': inverse_checks(),
              'denominator_normalization_example': periodic_normalization_check()}
    script = Path(__file__)
    result['script_sha256'] = hashlib.sha256(script.read_bytes()).hexdigest()
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
