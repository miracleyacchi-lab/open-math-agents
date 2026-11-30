#!/usr/bin/env python3
"""Exact finite audits for bounded anchored forests and moving 5-budget.

No infinite prime family or full E solution is asserted. The variable-u model
is explicitly an integer-label model; only the listed controls are prime trees.
Uses Python standard library only.
"""
from fractions import Fraction
from math import isqrt, prod, lcm


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def val(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def tree_control(ell, u, v):
    x = 2**u * 5**v * ell - 1
    g = 2*x - 1
    assert len({ell, x, g}) == 3
    assert all(is_prime(p) for p in (ell, x, g))
    assert ell == 31 and ell + 1 == 32
    assert x + 1 == 2**u * 5**v * ell
    assert g + 1 == 2*x
    assert g % 8 == 5
    assert val(g+1, 2) == 1
    assert sum(val(p+1, 5) for p in (ell, x, g)) == v
    a = (g - 1)//2
    assert a % 4 == 2
    assert pow(2, a, g) == g - 1
    f = prod((Fraction(p+1, p) for p in (ell, x, g)), start=Fraction(1))
    assert f == Fraction(2**(u+6)*5**v, g)
    assert f == Fraction(32, 31) + Fraction(96, 31*g)
    print(f"u={u}, V={v}, vertices={(ell,x,g)}, source exponent a={a}")
    print(f"  exact F={f}; leaf=31; root u_g=1; all-prime trial division PASS")
    return g, f


def main():
    print("CASE II FINITE CORE AND MOVING BUDGET AUDIT")
    print("Actual prime controls; no full E or infinite prime family asserted.")
    for u in (7, 13):
        tree_control(31, u, 0)
    previous = None
    for u in (8, 14):
        g, f = tree_control(31, u, 1)
        if previous:
            assert g > previous[0] and f < previous[1]
        previous = (g, f)

    print("\nInteger-label model (NOT a prime forest for all u)")
    composite_stages = 0
    for u in range(8, 101, 2):
        x = 5*2**u*31-1
        g = 2*x-1
        f = Fraction(32,31)*Fraction(x+1,x)*Fraction(g+1,g)
        assert f == Fraction(32,31) + Fraction(96,31*g)
        assert val(x+1,5) == 1 and val(g+1,5) == 0
        assert val(g+1,2) == 1
        assert 31 < x < g
        if u < 25 and (not is_prime(x) or not is_prime(g)):
            composite_stages += 1
    assert composite_stages > 0
    print("47 variable-u identities checked; cardinality=3; V=1 at each stage.")
    print("Fixed integer labels beyond31 eventually disappear; ancestors diverge.")
    print("Some controls are composite, so no infinite prime-family claim is made.")

    print("\nMoving large leaf, same finite 5-budget")
    for u in (4, 8):
        ell = 5*2**u-1
        g = 2*ell-1
        assert is_prime(ell) and is_prime(g)
        assert val(ell+1,5) == 1 and val(g+1,5) == 0
        assert g % 8 == 5
        assert pow(2,(g-1)//2,g) == g-1
        f = Fraction(ell+1,ell)*Fraction(g+1,g)
        assert f == Fraction(5*2**(u+1),g)
        print(f"u={u}, vertices={(ell,g)}, V=1, exact F={f}")
    print("Finite V bounds carrier count, not carrier labels or eventual absence.")

    print("\nFinite-stage removal of positive-budget components")
    for u, w in [(8, 5), (14, 7)]:
        positive = (31, 5*2**u*31-1, 10*2**u*31-3)
        pure = (8191, 2**w*8191-1, 2**(w+1)*8191-3)
        assert len(set(positive + pure)) == 6
        assert all(is_prime(p) for p in positive + pure)
        assert positive[1]+1 == 5*2**u*positive[0]
        assert positive[2]+1 == 2*positive[1]
        assert pure[0]+1 == 2**13
        assert pure[1]+1 == 2**w*pure[0]
        assert pure[2]+1 == 2*pure[1]
        assert sum(val(p+1,5) for p in positive) == 1
        assert sum(val(p+1,5) for p in pure) == 0
        assert all(p % 3 == 1 for p in pure)
        assert all(val(p+1,2) % 2 == 1 for p in pure)
        source_a = lcm((positive[2]-1)//2, (pure[2]-1)//2)
        assert source_a % 4 == 2
        assert all(pow(2,source_a,g) == g-1 for g in (positive[2],pure[2]))
        f_positive = prod((Fraction(p+1,p) for p in positive), start=Fraction(1))
        f_pure = prod((Fraction(p+1,p) for p in pure), start=Fraction(1))
        f_all = prod((Fraction(p+1,p) for p in positive+pure), start=Fraction(1))
        assert f_all == f_positive*f_pure < 2
        assert f_pure == Fraction(2**(w+14), pure[2]) > 1
        print(f"u={u}, w={w}, removed={positive}, pure remainder={pure}")
        print(f"  common source exponent a={source_a}; product division exact")
    print("These finite forests share a source exponent; full E is not asserted.")
    print("\nPASS: finite prime controls and integer-label identities verified.")
    print("See ERDOS1052_LOCAL_DICHOTOMY_AND_CYCLOTOMIC_BUDGET_20261129.md for the exact dichotomy and finite-core exhaustion theorem.")


if __name__ == '__main__':
    main()
