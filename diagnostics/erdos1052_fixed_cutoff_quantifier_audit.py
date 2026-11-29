#!/usr/bin/env python3
"""Adaptive cutoff quantifiers and bounded source-component consequences.

This audit uses standard-library exact arithmetic. The singleton labels 3^(2^n)
are an analytic countermodel ONLY: they are not all prime and do not form the
required ordinary-prime forest. No infinite prime family or H2 solution is
asserted. The general proofs are in proof.md.
"""
from fractions import Fraction
from math import isqrt, prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def order_two(p):
    assert p > 2 and is_prime(p)
    result = p - 1
    for d in factor(result):
        while result % d == 0 and pow(2, result // d, p) == 1:
            result //= d
    assert pow(2, result, p) == 1
    assert all(pow(2, result // d, p) != 1 for d in factor(result))
    return result


def delta(x):
    assert x >= 3 and isinstance(x, int)
    r = (x + 1).bit_length() - 1
    j = 0
    while 2 * 5 ** (j + 1) <= x + 1:
        j += 1
    return (Fraction(2 * r * (j + 1), x)
            + Fraction(8 * (j + 1), x + 1) + Fraction(1, 5**j))


def leaves(x):
    result = []
    v = 0
    while 2 * 5**v <= x + 1:
        u = 1
        while 2**u * 5**v <= x + 1:
            p = 2**u * 5**v - 1
            if p != 5 and is_prime(p):
                result.append((p, u, v))
            u += 1
        v += 1
    assert len({p for p, _, _ in result}) == len(result)
    return sorted(result)


def gaps(rho, last):
    result = [rho - 1]
    for n in range(1, last + 1):
        z = 2 * rho / result[-1]
        cutoff = (z.numerator + z.denominator - 1) // z.denominator
        result.append(min(result[-1] / 2,
                          Fraction(1, rho.denominator * cutoff**n)))
    return result


def dyadic_cutoff(rho, eta):
    h = 2
    while delta(2**h) > eta / (2 * rho):
        h += 1
    return 2**h, h


def complete_tree(root):
    vertices = set()
    children = {}
    us, vs = {}, {}
    pending = [root]
    while pending:
        p = pending.pop()
        if p in vertices or p in (2, 5) or not is_prime(p):
            return None
        vertices.add(p)
        f = factor(p + 1)
        us[p], vs[p] = f.pop(2), f.pop(5, 0)
        if any(e != 1 for e in f.values()):
            return None
        children[p] = tuple(f)
        assert all(c < p for c in f)
        pending.extend(f)
    return vertices, children, us, vs


def main():
    print("ADAPTIVE CUTOFF AND COMPONENT GROWTH AUDIT")
    print("All decimals are display only; acceptance uses integers/Fraction.")
    rho = Fraction(5, 4)
    eta = gaps(rho, 5)
    print("\nActual conservative cutoffs: M | log2 X_M | leaf-count certificate")
    expected_h = [15, 26, 66, 232, 1103]
    for m in range(1, 6):
        x, h = dyadic_cutoff(rho, eta[m])
        assert h == expected_h[m - 1]
        if m <= 2:
            count = len(leaves(x))
            assert count == [17, 34][m - 1]
            certificate = "N_X=" + str(count)
        else:
            count = len(leaves(10**6))
            assert count == 25 and x >= 10**6
            certificate = "N_X>=25"
        assert 3 * count > m
        print(m, h, certificate, sep=" | ")
    print("These finite rows do not assert 3*N_X>=M for every M.")
    print("The quantifier statement alone gives max size>=ceil((M+1)/N_X).")

    print("\nAnalytic singleton countermodel (NOT a prime forest)")
    base = 3
    target = Fraction(3, 2)
    total = Fraction(1)
    for j in range(9):
        p = base ** (2**j)
        total *= Fraction(p + 1, p)
        expected = target * (1 - Fraction(1, base ** (2**(j + 1))))
        assert total == expected < target
        assert (is_prime(p) == (j == 0))
        print("j=", j, "; components=", j + 1,
              "; every component size=1; exact telescoping identity accepted", sep="")
    for x in [3, 10, 100, 10000, 10**6]:
        p, count = base, 0
        marked = Fraction(1)
        while p <= x:
            marked *= Fraction(p + 1, p)
            count += 1
            p *= p
        tail = Fraction(p, p - 1)
        assert marked * tail == target
        assert tail - 1 <= Fraction(1, x) < delta(x)
        if delta(x) < 1:
            assert tail < 1 / (1 - delta(x))
        print("X=", x, "; marked vertices=", count,
              "; fixed-X count finite; rational tail bound accepted", sep="")
    model_eta = gaps(target, 5)
    for m in range(1, 6):
        x, h = dyadic_cutoff(target, model_eta[m])
        p, count = base, 0
        while p <= x:
            count += 1
            p *= p
        assert count > m
        assert target / p < target * delta(x) <= model_eta[m] / 2
        print("Model adaptive M=", m, "; log2X=", h,
              "; singleton count=", count, ">M", sep="")
    print("The model has a dyadic rational limit and a stronger uniform tail,")
    print("yet no component grows. Prime closure is deliberately not asserted.")

    print("\nUniform three-vertex bound: singleton-leaf limit upper bounds")
    all_leaves = leaves(10**6)
    assert len(all_leaves) == 25
    finite_product = prod((Fraction(p + 1, p) for p, _, _ in all_leaves),
                          start=Fraction(1))
    tail_bound = delta(10**6)
    universal_upper = finite_product / (1 - tail_bound)
    no_three_upper = universal_upper * Fraction(3, 4)
    assert universal_upper < Fraction(427, 250)
    assert no_three_upper < Fraction(1281, 1000)
    pure_product = prod((Fraction(p + 1, p) for p, _, v in all_leaves if v == 0),
                        start=Fraction(1))
    pure_upper = pure_product / (1 - tail_bound)
    assert pure_upper < Fraction(1587, 1000)
    print("finite leaf product:", float(finite_product))
    print("all-leaf upper:", float(universal_upper), "<427/250: exact")
    print("without3 upper:", float(no_three_upper), "<1281/1000: exact")
    print("pure-leaf upper:", float(pure_upper), "<1587/1000: exact")
    print("These exclude rho above the respective thresholds only.")

    print("\nFinite source-root checks for the size<=2 leaf lower bound")
    checked = 0
    for root in range(3, 5001, 2):
        if root == 5 or not is_prime(root):
            continue
        order = order_two(root)
        if order % 2:
            continue
        tree = complete_tree(root)
        if tree is None:
            continue
        vertices, children, us, vs = tree
        if len(vertices) > 2:
            continue
        e = sum(vs.values())
        assert us[root] <= 2
        assert min(vertices) >= Fraction(root + 1, 4 * 5**e)
        assert pow(2, order // 2, root) == root - 1
        checked += 1
    assert checked > 0
    print("Accepted exact source-compatible size<=2 trees:", checked)

    print("\nThree-vertex finite controls with two large ancestors")
    for u, x, g in [(7, 3967, 7933), (13, 253951, 507901)]:
        assert x == 2**u * 31 - 1 and g == 2*x - 1
        assert all(is_prime(p) for p in [31, x, g])
        tree = complete_tree(g)
        vertices, children, us, vs = tree
        assert vertices == {31, x, g}
        assert us[g] == 1 and sum(vs.values()) == 0
        assert order_two(g) % 4 == 0
        value = prod((Fraction(p+1, p) for p in vertices), start=Fraction(1))
        assert value == Fraction(32,31) + Fraction(96,31*g)
        print("u=", u, "; fixed leaf31; two ancestors=", (x,g), sep="")
    print("No infinite prime subsequence or source exponent q-primality claimed.")

    print("\nPASS: all exact quantifier, cutoff, and bounded-component checks.")
    print("The N-2 local-component theorem is proved in")
    print("ERDOS1052_LIMIT_COMPONENTS_AND_MULTICHAIN_OBSTRUCTIONS_20261129.md, Section 8.")
    print("No general fixed-e finiteness or H2 proof is asserted.")


if __name__ == "__main__":
    main()

