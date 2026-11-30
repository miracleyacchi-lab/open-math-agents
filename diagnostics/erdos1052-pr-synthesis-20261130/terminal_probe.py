#!/usr/bin/env python3
"""Exact bounded check for terminal five-source primes, 1 <= k <= 13.

No third-party libraries or probabilistic primality tests are used.
Primes are certified by a complete n-1 factorization and Lucas certificates;
the small prime factors appearing in those factorizations are trial-divided.
Composites are certified by explicit proper divisors. Orders are certified
by modular powers at the candidate order and at order/q for every prime q.
"""
from math import gcd, isqrt, prod
import json

D = [5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29,
     31, 32, 34, 37, 38]
L = [11497, 18013, 11071]
COMPOSITE_DIVISOR = {1: 7, 4: 7, 5: 17, 6: 113, 7: 7,
                     9: 127, 10: 7, 11: 457, 13: 7}
# k: (prime factorization of p-1, Lucas base, exact order of 5)
CERTIFICATES = {
    2: ({2: 5, 3: 1, 13: 1}, 7, 624),
    3: ({2: 4, 3: 2, 7: 1, 31: 1}, 23, 1736),
    8: ({2: 7, 3: 1, 13: 1, 17: 1, 313: 1, 11489: 1},
        21, 25431315104),
    12: ({2: 6, 3: 2, 7: 1, 13: 1, 31: 1, 313: 1,
          601: 1, 390001: 1}, 11, 19868214925130208),
}


def trial_prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def main():
    assert set(COMPOSITE_DIVISOR).isdisjoint(CERTIFICATES)
    assert set(COMPOSITE_DIVISOR) | set(CERTIFICATES) == set(range(1, 14))
    rows = []
    for k in range(1, 14):
        p = 2 * 5 ** (2 * k) - 1
        assert p < 2 ** 64
        if k in COMPOSITE_DIVISOR:
            d = COMPOSITE_DIVISOR[k]
            assert 1 < d < p and p % d == 0
            rows.append(dict(k=k, p=p, prime=False, proper_divisor=d))
            continue

        factors, base, order = CERTIFICATES[k]
        assert prod(q ** v for q, v in factors.items()) == p - 1
        assert all(trial_prime(q) for q in factors)
        assert pow(base, p - 1, p) == 1
        lucas_residues = {q: pow(base, (p - 1) // q, p) for q in factors}
        assert all(gcd(r - 1, p) == 1 for r in lucas_residues.values())
        # The preceding complete n-1 Lucas certificate proves p is prime.

        assert (p - 1) % order == 0
        order_primes = [q for q in factors if order % q == 0]
        order_factorization = {}
        remainder = order
        for q in order_primes:
            v = 0
            while remainder % q == 0:
                remainder //= q
                v += 1
            order_factorization[q] = v
        assert remainder == 1
        assert pow(5, order, p) == 1
        order_residues = {q: pow(5, order // q, p) for q in order_primes}
        assert all(r != 1 for r in order_residues.values())
        # Hence the asserted order is exact, not merely an upper bound.
        assert order % 2 == 0
        e = order // 2
        assert pow(5, e, p) == p - 1

        d_residues = {d: e % (2 * d) for d in D}
        l_residues = {ell: e % ell for ell in L}
        failures = []
        if e < 41:
            failures.append('e < 41')
        if e % 8 == 0:
            failures.append('8 divides e')
        if e % 2 and e % 6 != 1:
            failures.append('odd e is not 1 modulo 6')
        failures += [f'e modulo {2*d} equals {d}'
                     for d, r in d_residues.items() if r == d]
        failures += [f'{ell} divides e'
                     for ell, r in l_residues.items() if r == 0]
        assert failures

        # Every solution of 5^e == -1 modulo p is an odd multiple of this
        # least positive e. These particular obstructions persist under
        # every odd multiple, so no larger exponent can evade them.
        if k == 3:
            assert e % 56 == 28
        else:
            assert e % 8 == 0
        rows.append(dict(k=k, p=p, prime=True,
                         p_minus_one_factors=factors, lucas_base=base,
                         lucas_residues=lucas_residues,
                         lucas_gcds={q: gcd(r-1, p)
                                     for q, r in lucas_residues.items()},
                         order=order, order_factors=order_factorization,
                         order_residues=order_residues, least_e=e,
                         e_mod_8=e % 8, e_mod_6=e % 6,
                         d_filter_residues=d_residues,
                         l_filter_residues=l_residues,
                         failures=failures))
    print(json.dumps(dict(range='1 <= k <= 13', eligible_count=0,
                          all_positive_exponents_excluded=True, rows=rows),
                     indent=2))


if __name__ == '__main__':
    main()
