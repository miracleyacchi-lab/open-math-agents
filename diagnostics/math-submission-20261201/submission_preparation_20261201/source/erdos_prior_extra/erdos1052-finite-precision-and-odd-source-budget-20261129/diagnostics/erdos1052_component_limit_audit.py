#!/usr/bin/env python3
"""Exact finite audits of bounded-cardinality gaps and component limits.

Standard library only. Local controls are not claimed to extend to full
solutions. No infinite prime-chain or infinite-family existence is asserted.
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def ceil_fraction(x):
    return (x.numerator + x.denominator - 1) // x.denominator


def abundance(vertices):
    return prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))


def gap_recursion(target, maximum_size):
    assert target > 1
    gaps = [target - 1]
    cutoffs = [None]
    for j in range(1, maximum_size + 1):
        cutoff = ceil_fraction(2 * target / gaps[-1])
        gap = min(gaps[-1] / 2, Fraction(1, target.denominator * cutoff**j))
        assert cutoff >= 1 and 0 < gap <= gaps[-1] / 2
        cutoffs.append(cutoff)
        gaps.append(gap)
    return cutoffs, gaps


def valuation(n, p):
    assert n > 0 and p > 1
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def uniform_delta(x):
    assert x >= 3
    r = (x + 1).bit_length() - 1
    j = 0
    while 2 * 5**(j + 1) <= x + 1:
        j += 1
    return (Fraction(2 * r * (j + 1), x)
            + Fraction(8 * (j + 1), x + 1)
            + Fraction(1, 5**j))


def prime_order_two(p):
    assert is_prime(p) and p > 2
    x = 1
    for h in range(1, p):
        x = 2 * x % p
        if x == 1:
            return h
    raise AssertionError("Fermat order failure")


def main():
    print("ERDOS1052: component-limit and bounded-cardinality exact audit")
    target = Fraction(5, 4)
    cutoffs, gaps = gap_recursion(target, 3)
    assert gaps == [Fraction(1, 4), Fraction(1, 40), Fraction(1, 40000),
                    Fraction(1, 4 * 10**15)]
    q_bounds = [2 * target / eta for eta in gaps]
    assert q_bounds == [10, 100, 100000, 10**16]
    print("R=5/4: N | M_N | eta_N | conditional q<2R/eta_N")
    for n, (cutoff, gap, bound) in enumerate(zip(cutoffs, gaps, q_bounds)):
        print(n, cutoff, gap, bound, sep=" | ")

    primes = [p for p in range(3, 100) if p != 5 and is_prime(p)]
    checked = 0
    for n in range(4):
        for size in range(n + 1):
            for subset in combinations(primes, size):
                value = abundance(subset)
                if value < target:
                    assert target - value >= gaps[n]
                    checked += 1
    print("Exact below-target finite-set gap checks:", checked)
    print("The recurrence uses numerator1, including sets smaller thanN.")

    print("Adaptive marked-union cutoff: M | X_M | Delta(X_M) | Q_M")
    for n, expected_x, expected_q in [(1, 32768, 200), (2, 67108864, 200000)]:
        eta = gaps[n]
        x = 4
        while uniform_delta(x) > eta / (2 * target):
            x *= 2
        cutoff_q = ceil_fraction(4 * target / eta)
        assert x == expected_x and cutoff_q == expected_q
        delta = uniform_delta(x)
        assert 0 < delta <= eta / (2 * target) < 1
        assert target * (delta + Fraction(2, cutoff_q)) <= eta
        for q in [cutoff_q, cutoff_q + 1, cutoff_q * 2]:
            z = Fraction(1, 2**q)
            lower = target * (1 - Fraction(1, q)) * (1 - delta) / (1 + z)
            assert target - lower < target * (delta + Fraction(1, q) + z)
            assert target - lower < target * (delta + Fraction(2, q)) <= eta
        print(n, x, delta, cutoff_q, sep=" | ")
    print("For everyM there existX_M,Q_M; this does NOT assert one fixedX for allM.")

    for q in [3, 5, 7, 61, 761]:
        for t in [0, 1, 2]:
            a = 2**t * q
            correction = Fraction(1, 2**a)
            lower = target * Fraction(q - 1, q) / (1 + correction)
            upper = target / (1 + correction)
            assert lower < upper < target
            assert target - lower < target * (Fraction(1, q) + correction)
            assert target * (Fraction(1, q) + correction) < 2 * target / q
    print("R-F(B)<2R/q: 15 exact finite controls passed.")

    # Complete local source tree. It is not a full balance solution.
    tree = {733: (1, 0, (367,)), 367: (4, 0, (23,)),
            23: (3, 0, (3,)), 3: (2, 0, ())}
    assert all(is_prime(p) for p in tree)
    parents = {p: 0 for p in tree}
    for p, (u, v, children) in tree.items():
        assert p + 1 == 2**u * 5**v * prod(children)
        for child in children:
            assert child in tree and child < p
            parents[child] += 1
    assert parents[733] == 0
    assert all(parents[p] == 1 for p in tree if p != 733)
    total_u = sum(u for u, _, _ in tree.values())
    total_v = sum(v for _, v, _ in tree.values())
    value = abundance(tree)
    assert total_u == 10 and total_v == 0
    assert value == Fraction(2**total_u, 733)
    assert 1 < value < 2
    assert 733 < 2**total_u * 5**total_v
    assert 2**total_u < 2 * 733
    assert prime_order_two(733) == 244
    assert pow(2, 122, 733) == 732 and valuation(122, 2) == 1
    print("Local control: 733->367->23->3; q=61,t=1,U=10,V=0.")
    print("Rootu=1; internal reset at367 hasu=4.")
    print("F(tree)=", value, "; not a full(E)solution.", sep="")

    cores = [([], 0, 0, 1), ([3], 2, 0, 3), ([41, 3, 7], 6, 0, 41)]
    for core, uc, vc, roots_product in cores:
        c = abundance(core)
        assert c == Fraction(2**uc * 5**vc, roots_product)
        # Arithmetic ratio control; no full solution is asserted.
        c2 = Fraction(5**3, 2**6)
        ratio = c2 / c
        assert ratio == Fraction(5**(3 - vc) * roots_product, 2**(6 + uc))
        assert ratio.denominator == 2**(6 + uc)
    print("Complete-core telescoping and dyadic denominator: 3 controls passed.")

    print("Fixed-leaf all-u=1 runs stop before ord_leaf(2):")
    for leaf in [3, 7, 31, 127]:
        order = prime_order_two(leaf)
        terms = [leaf]
        while is_prime(2 * terms[-1] - 1):
            terms.append(2 * terms[-1] - 1)
        assert len(terms) - 1 < order
        return_term = 2**order * (leaf - 1) + 1
        assert return_term > leaf and return_term % leaf == 0
        print("leaf=", leaf, ", order=", order, ", prime run=", terms, sep="")
    print("The run from3 includes5: generic chain control, not a P-tree.")
    print("PASS: all exact finite component-limit controls passed.")
    print("No general H2 solution or infinite-family existence is claimed.")


if __name__ == "__main__":
    main()

