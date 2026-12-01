#!/usr/bin/env python3
"""Exact finite audit for ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md (Python standard library only).

This program proves no existence of infinite prime chains and no global H2
nonexistence claim.  It verifies the finite certificates, identities and
integer bounds stated in the accompanying note.
"""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def forest_data(vertices):
    vertices = set(vertices)
    assert all(is_prime(p) and p not in (2, 5) for p in vertices)
    supplied = set()
    children = {}
    U = V = 0
    for w in sorted(vertices):
        ff = factor(w + 1)
        U += ff.pop(2, 0)
        V += ff.pop(5, 0)
        assert all(exponent == 1 for exponent in ff.values())
        assert set(ff) <= vertices
        assert not supplied.intersection(ff)
        supplied.update(ff)
        children[w] = set(ff)
    roots = vertices - supplied
    leaves = {w for w in vertices if not children[w]}
    F = prod(Fraction(p + 1, p) for p in vertices)
    assert F == Fraction(2**U * 5**V, prod(roots))
    assert sum(len(cc) - 1 for cc in children.values() if len(cc) > 1) == (
        len(leaves) - len(roots)
    )
    return U, V, roots, leaves, children, F


def powers_two_in_open_interval(lo, hi):
    """All integer powers of two in an exact positive rational interval."""
    assert 0 < lo < hi
    power = Fraction(1)
    exponent = 0
    while power > lo:
        power /= 2
        exponent -= 1
    found = []
    while power < hi:
        if power > lo:
            found.append(exponent)
        power *= 2
        exponent += 1
    return found


def main():
    print("EXACT MULTICHAIN AND BRANCHING AUDIT")
    bases = (31, 151, 631, 8191)
    core = {31, 151, 19, 631, 79, 8191}
    U, V, roots, leaves, children, F = forest_data(core)
    assert roots == set(bases)
    assert U == 30 and V == 2
    assert F == Fraction(26843545600, 24193846801)
    assert all(p % 3 == 1 for p in core)
    assert 3 not in core and len(leaves) == 4
    assert all(p % 30 == 1 for p in bases)
    print(f"finite core: vertices={sorted(core)}")
    print(f"roots={sorted(roots)}, leaves={sorted(leaves)}, U={U}, V={V}")
    print(f"F(core)={F} = {float(F):.16f}")

    pair_checks = 0
    for b, d in combinations(bases, 2):
        lo, hi = Fraction(d - 1, b), Fraction(d, b - 1)
        assert powers_two_in_open_interval(lo, hi) == []
        pair_checks += 1
    core_checks = 0
    for b in bases:
        for x in core:
            if x > b:
                assert powers_two_in_open_interval(
                    Fraction(x, b), Fraction(x, b - 1)
                ) == []
                core_checks += 1
    print(f"automatic disjointness: {pair_checks} tail pairs, "
          f"{core_checks} tail/core noncollision intervals")

    assert is_prime(31) and is_prime(61)
    assert 2 * 31 - 1 == 61
    assert 2 * 61 - 1 == 121 == 11**2
    assert not is_prime(121)
    first_large_bound = Fraction(1, 2**5) / (1 - Fraction(1, 2))
    second_large_bound = Fraction(1, 2) + Fraction(1, 2**6) / (
        1 - Fraction(1, 2)
    )
    delta31 = max(first_large_bound, second_large_bound)
    assert delta31 == Fraction(17, 32)

    mu, H, k, m = 125, 5**39, 41, 95
    Rstar = Fraction(2**mu, H)
    target = Fraction(5**k, 2**m)
    assert mu == U + m and H == 5 ** (k - V)
    assert target == F * prod(bases) / Rstar
    assert 1 < F < target < 2
    raw_upper = F * prod(Fraction(p, p - 1) for p in bases)
    corrected_upper = F * Fraction(31, 31 - delta31) * prod(
        Fraction(p, p - 1) for p in bases[1:]
    )
    assert corrected_upper == Fraction(4294967296, 3773030625)
    assert corrected_upper < target < raw_upper
    print("four-tail certificate:")
    print(f"  Rstar = 2^{mu}/5^39 = {Rstar}")
    print(f"  target = 5^{k}/2^{m} = {target} = {float(target):.16f}")
    print(f"  raw upper = {raw_upper} = {float(raw_upper):.16f}")
    print(f"  delta31 <= {delta31}")
    print(f"  corrected upper = {corrected_upper} = {float(corrected_upper):.16f}")
    print(f"  exact positive target gap = {target - corrected_upper}")

    # Finite rational checks of the algebraic product-gap identity.  These
    # are checks of the identity, not samples asserted to be prime tails.
    gap_cases = 0
    for c in range(2, 7):
        pp = (31, 151, 331, 631, 1051, 1231)[:c]
        for rr in product((1, 3), repeat=c):
            theta = tuple(Fraction(1, 2 ** (r + 2)) for r in rr)
            exact_gap = prod(pp) - prod(
                Fraction(p) - th for p, th in zip(pp, theta)
            )
            linear_bound = sum(
                theta[i] * prod(pp[h] for h in range(c) if h != i)
                for i in range(c)
            )
            assert 0 < exact_gap < linear_bound
            gap_cases += 1
    print(f"general-c exact product-gap checks: {gap_cases}")

    phase_cases = 0
    for c in range(2, 7):
        for nu in range(c + 1):
            for oddH in (1, 3, 5, 7, 11, 25, 125):
                for N in range(1, 17):
                    residue = (oddH * 13**nu - 2**N) % 30
                    assert residue in range(1, 30, 2)
                    # Use the exact integer itself; if positive, its least
                    # positive residue is a valid lower bound.
                    E = oddH * 13**nu - 2**N
                    if E > 0:
                        assert E >= residue
                    phase_cases += 1
    print(f"mod-30 odd residue checks: {phase_cases}")

    # For an explicit positive gap, enlarging the modulus can improve
    # the integer lower bound while the exact integer remains strongest.
    E = H * prod(bases) - 2**mu
    assert E > 0 and E % 2 == 1
    residues = {M: E % M for M in (30, 210, 2310)}
    assert all(0 < value <= E for value in residues.values())
    print(f"exact initial E={E}, small-prime lower bounds={residues}")

    # The exponent lower bounds are a deduction from the increasing odd
    # integer spacing, not an enumeration of all Mersenne primes.
    for L in range(1, 101):
        assert sum(2 * i + 1 for i in range(1, L + 1)) == L * (L + 2)
        assert 2 + sum(2 * i - 1 for i in range(2, L + 1)) == L**2 + 1
    print("leaf-exponent sum identities checked for L=1..100")

    star = {7, 31, 127, 55117}
    U, V, roots, leaves, children, F = forest_data(star)
    L, I = len(leaves), len(star) - len(leaves)
    g = 55117
    assert roots == {g} and leaves == {7, 31, 127}
    assert 2 * 7 * 31 * 127 - 1 == g
    assert U == 16 and V == 0 and U == L * (L + 2) + I
    assert all(p % 3 == 1 for p in star)
    assert 1 < F == Fraction(65536, 55117) < 2
    assert 2 ** (U - 1) < g < 2**U
    q, order = 1531, 6124
    assert is_prime(q) and order == 4 * q
    assert pow(2, order, g) == 1
    for prime_divisor in factor(order):
        assert pow(2, order // prime_divisor, g) != 1
    assert pow(2, 2 * q, g) == g - 1
    assert (g - 1) % (4 * q) == 0
    print("sharp branching example:")
    print(f"  vertices={sorted(star)}, L={L}, I={I}, U={U}, V={V}")
    print(f"  F={F} = {float(F):.16f}")
    print(f"  ord_{g}(2)={order}=4*{q}; 2^(2*{q})=-1 mod {g}")
    print(f"  branching excess={sum(len(cc)-1 for cc in children.values() if len(cc)>1)}")

    # Pure-forest chain-cover bounds and their exact Case-II consequences.
    cap1 = Fraction(4, 3) * Fraction(12, 11)
    cap2 = Fraction(4, 3) * Fraction(16, 15) * Fraction(48, 47)
    assert cap1 == Fraction(16, 11)
    assert cap2 == Fraction(1024, 705) < cap1
    assert cap1.denominator % 2 == cap2.denominator % 2 == 1
    print(f"pure no-3 forest caps: {cap1}, refined {cap2}")
    tail_checks = 0
    for h in range(3, 104, 2):
        tail_sum = Fraction(1, 2 ** (h + 1)) / (1 - Fraction(1, 4))
        assert tail_sum == Fraction(2, 3 * 2**h)
        Bh = 1 / (1 - tail_sum)
        N = 3 * 2 ** (h - 1) - 1
        assert Bh == Fraction(N + 1, N)
        assert 2**h < N < 2 ** (h + 1)
        # Positive E_h is at least 1. A denominator exponent <= h
        # cannot meet E_h/2^n <= 1/N.
        assert Fraction(1, 2**h) > Fraction(1, N)
        for n in range(max(1, h - 3), h + 1):
            for E in (1, 3, 5, 7, 9):
                assert Fraction(E, 2**n) > Fraction(1, N)
                tail_checks += 1
    assert Fraction(3 * 2**2, 3 * 2**2 - 1) == Fraction(12, 11)
    assert Fraction(3 * 2**4, 3 * 2**4 - 1) == Fraction(48, 47)
    # Rational examples of the forcing thresholds; these are not asserted
    # to be realized Case-II limits.
    assert Fraction(5, 4) > Fraction(12, 11)
    assert Fraction(135, 128) > Fraction(48, 47)
    assert Fraction(135, 128) < Fraction(12, 11)
    print(f"Case-II finite-core valuation bound mu+U_h>=h+1: {tail_checks} exact controls")
    print("small-leaf thresholds: rho'>12/11 forces 7; rho'>48/47 forces 7 or 31")
    print("ALL EXACT FINITE CHECKS PASSED")


if __name__ == "__main__":
    main()
