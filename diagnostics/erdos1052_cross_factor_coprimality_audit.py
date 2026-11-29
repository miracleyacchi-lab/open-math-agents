#!/usr/bin/env python3
"""Exact certificates and bounded prime scan for Erdős1052 cross-factor gcd.

No external dependencies, probabilistic primality or guessed intervals.
Each witness is an exact modular computation. The universal implication
requires the parent unitary-perfect balance; this is not an H2 proof.
"""
from math import isqrt

LIMIT = 40_000
PAIRS = ((13, 6, 2), (313, 78, 4), (2953, 246, 164))
# Explicit simultaneous exponent pairs surviving the displayed H2
# exponent-only filters. They do NOT claim existence of unitary-perfect n.
DISPLAYED_RESIDUE_SURVIVOR_PAIRS = ((6, 46, 13), (78, 44, 313), (246, 164, 2953))
FORBIDDEN_E_DIVISORS = frozenset(
    (5, 6, 7, 8, 10, 12, 13, 14, 16, 19,
     20, 22, 26, 28, 29, 31, 32, 34, 37, 38)
)

def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))

def least_prime_factors(limit):
    sieve = list(range(limit + 1))
    sieve[0] = 0
    sieve[1] = 1
    for p in range(2, isqrt(limit) + 1):
        if sieve[p] == p:
            for m in range(p*p, limit + 1, p):
                if sieve[m] == m:
                    sieve[m] = p
    return sieve

def prime_factors(n, least):
    out = []
    while n > 1:
        p = least[n]
        out.append(p)
        while n % p == 0:
            n //= p
    return out

def multiplicative_order(base, p, least):
    assert p > base and least[p] == p
    o = p - 1
    for factor in prime_factors(o, least):
        while o % factor == 0 and pow(base, o // factor, p) == 1:
            o //= factor
    assert pow(base, o, p) == 1
    return o

def test_named_witnesses():
    for q, a_seed, e_seed in PAIRS:
        assert prime(q) and q not in (2, 5)
        assert a_seed % 2 == 0 and e_seed % 2 == 0
        assert pow(2, a_seed, q) == q-1
        assert pow(5, e_seed, q) == q-1
        print(f"EXACT_CROSS_FACTOR_WITNESS q={q} a_seed={a_seed} e_seed={e_seed}")

def test_displayed_residue_survivors():
    for a, e, q in DISPLAYED_RESIDUE_SURVIVOR_PAIRS:
        assert 0 < a and e >= 41 and a % 4 == 2
        assert a % 6 not in (3, 5) and a % 10 != 5 and a % 14 != 7
        assert e % 8 != 0 and all(e % (2*d) != d for d in FORBIDDEN_E_DIVISORS)
        assert all(e % d != 0 for d in (11071, 11497, 18013))
        assert pow(2, a, q) == q-1 and pow(5, e, q) == q-1
        print(f"DISPLAYED_RESIDUE_PAIR_IMPOSSIBLE a={a} e={e} common_prime={q}")

def scan():
    least = least_prime_factors(LIMIT)
    out = []
    for q in range(7, LIMIT + 1):
        if least[q] != q:
            continue
        oa = multiplicative_order(2, q, least)
        oe = multiplicative_order(5, q, least)
        if oa % 2 or oe % 2:
            continue
        a_seed, e_seed = oa//2, oe//2
        if a_seed > 400 or e_seed > 400:
            continue
        if a_seed % 4 != 2 or e_seed % 8 == 0:
            continue
        if any(e_seed % (2*d) == d for d in FORBIDDEN_E_DIVISORS):
            continue
        assert pow(2,a_seed,q) == q-1
        assert pow(5,e_seed,q) == q-1
        out.append((q,a_seed,e_seed))
    return out

if __name__ == "__main__":
    test_named_witnesses()
    test_displayed_residue_survivors()
    results = scan()
    print(f"BOUNDED_CROSS_FACTOR_ROWS={len(results)} PRIME_LIMIT={LIMIT}")
    for q, a, e in results:
        print(f"q={q:5} a_seed={a:3} e_seed={e:3}")
    assert len(results) == 20, f"unexpected scan count {len(results)}"
    assert all(x in results for x in PAIRS)
    print("EXACT_BOUNDED_CROSS_FACTOR_SCAN_ACCEPTED")
