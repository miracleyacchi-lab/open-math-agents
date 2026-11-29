#!/usr/bin/env python3
"""Exact finite checks for source precision and leaf budgets.

The infinite-range statements are proved in ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md.  Only Python's standard
library is used.  Full (E) controls below are not counterexamples to H2.
"""
from fractions import Fraction
from math import isqrt, prod


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def val(n, p):
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


def F(vertices):
    return prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))


def forest(vertices):
    vertices = set(vertices)
    assert all(is_prime(p) and p not in (2, 5) for p in vertices)
    children = {}
    incoming = {p: 0 for p in vertices}
    for p in vertices:
        f = factor(p + 1)
        children[p] = {q for q in f if q not in (2, 5)}
        assert children[p] <= vertices
        assert all(f[q] == 1 for q in children[p])
        for q in children[p]:
            assert q < p
            incoming[q] += 1
            assert incoming[q] == 1
    roots = {p for p in vertices if incoming[p] == 0}
    leaves = {p for p in vertices if not children[p]}
    U = sum(val(p + 1, 2) for p in vertices)
    V = sum(val(p + 1, 5) for p in vertices)
    G = prod(roots)
    assert F(vertices) == Fraction((1 << U) * 5**V, G)
    assert sum(len(c) - 1 for c in children.values() if len(c) >= 2) == len(leaves) - len(roots)
    return U, V, G, roots, leaves


def full_control(a, e, ordinary, S2, S5, P, R, R0):
    ordinary, S2, S5, P, R, R0 = map(set, (ordinary, S2, S5, P, R, R0))
    assert S2.isdisjoint(S5) and ordinary == S2 | S5
    assert P.isdisjoint(R) and S2 == P | R and R0 <= R
    lhs = ((1 << a) + 1) * (5**e + 1) * prod(p + 1 for p in ordinary)
    rhs = (1 << (a + 1)) * 5**e * prod(ordinary)
    assert lhs == rhs
    U2, V2, G2, roots2, _ = forest(S2)
    m, V5, _, roots5, _ = forest(S5)
    U, VP, G, rootsP, leavesP = forest(P)
    W, V, H, rootsR, _ = forest(R)
    U0, V0, G0, _, _ = forest(R0)
    tau = val((1 << a) + 1, 5)
    k = e - V5
    C2 = Fraction(5**k, 1 << m)
    assert 1 < C2 < 2 and VP == 0
    assert U + W == a - m and tau + V == k
    assert 5**tau * G * H == (1 << a) + 1
    assert all(((1 << a) + 1) % g == 0 for g in roots2)
    assert all((5**e + 1) % g == 0 for g in roots5)
    A, mu, T = 5**(k - V0) * G0, m + U0, W - U0
    D, E = A * (1 << T) - 5**tau * H, A * G - (1 << (mu + U))
    rho = Fraction(A, 1 << mu)
    moving = C2 / F(R)
    whole_gap = C2 - F(S2)
    fixed_gap = rho - F(P)
    assert moving == Fraction(5**tau * H, 1 << (m + W))
    assert moving - F(P) == Fraction(1, (1 << (m + W)) * G)
    assert whole_gap == C2 / ((1 << a) + 1)
    assert (1 << T) * E == D * G + 1
    assert fixed_gap == Fraction(E, (1 << mu) * G)
    assert fixed_gap == Fraction(D * G + 1, (1 << (mu + T)) * G)
    if R != R0:
        assert T >= 1 and D > 0 and D % 2
        assert fixed_gap > Fraction(1, 1 << (m + W))
        assert fixed_gap / whole_gap > Fraction(1 << U, 1) / C2
        for x in R - R0:
            assert fixed_gap > rho / (x + 1)
        if T >= 2:
            assert all(g % 4 == 1 for g in rootsP | rootsR)
            assert D % 4 == 3 and D >= 3
    else:
        assert (T, D, E) == (0, 0, 1)
    print(f"BASE_E_CONTROL a={a}, e={e}, equality={lhs}")
    print(f"  U={U}, W={W}, A={A}, mu={mu}, T={T}, D={D}, E={E}, G={G}, H={H}")
    print(f"  integer_bridge={(1 << T) * E}={D * G + 1}; full_gap={whole_gap}; fixed_gap={fixed_gap}")


def leaf_budget(vertices, a):
    U, V, G, roots, leaves = forest(vertices)
    N, L, R = len(vertices), len(leaves), len(roots)
    assert V == 0 and 3 not in vertices and all(p % 3 == 1 for p in vertices)
    assert all(val(p + 1, 2) % 2 for p in vertices)
    assert all(pow(2, a, g) == g - 1 for g in roots)
    exponents = sorted(val(p + 1, 2) for p in leaves)
    assert all(is_prime(r) and r >= 3 and r % 2 for r in exponents)
    assert len(set(exponents)) == L
    assert all((1 << r) - 1 in leaves for r in exponents)
    assert not roots & leaves
    assert sum(exponents) >= L * (L + 2)
    assert U >= N + L * (L + 1)
    assert U >= L * (L + 2) + R
    assert U >= R * R + 3 * R
    assert (U - N) % 2 == 0
    assert F(vertices) < 2
    assert G > (1 << (U - 1))
    print(f"PURE_LEAF_BUDGET N={N}, L={L}, R={R}, U={U}, source_a={a}; PASS")


def main():
    full_control(6, 1, {3, 7, 13}, {7, 13}, {3}, {7, 13}, set(), set())
    full_control(18, 4,
                 {3, 7, 11, 13, 19, 37, 79, 109, 157, 313},
                 {3, 7, 11, 13, 19, 37, 109}, {79, 157, 313},
                 {7, 13}, {3, 11, 19, 37, 109}, {3, 11, 19})
    leaf_budget({7, 13}, 6)
    leaf_budget({7, 13, 31, 61}, 30)
    leaf_budget({7, 13, 31, 3967, 7933}, 3966)
    prime_cases = 0
    for q in range(3, 501, 2):
        if q == 5 or not is_prime(q):
            continue
        n = (1 << (2 * q)) + 1
        assert n % 5 == 0 and (n // 5) % (4 * q) == 1
        assert pow(2, 2 * q, 20 * q) == 4
        prime_cases += 1
    print(f"FERMAT_SOURCE_CONGRUENCE_IDENTITIES={prime_cases}")
    arithmetic_cases = 0
    # Purely arithmetic controls of the exact gap. These are not prime forests.
    for a in range(3, 61):
        for U in range(1, a):
            G = (1 << a) + 1
            H = 1
            target = Fraction(H, 1 << (a - U))
            pure_value = Fraction(1 << U, G)
            assert target - pure_value == Fraction(1, (1 << (a - U)) * G)
            arithmetic_cases += 1
    print(f"UNIT_NUMERATOR_ARITHMETIC_IDENTITIES={arithmetic_cases}")
    print("PASS: full-E controls, exact precision bridge, source congruences, and leaf budgets")
    print("No H2 solution or infinite prime family is asserted; see ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md for theorems.")


if __name__ == '__main__':
    main()
