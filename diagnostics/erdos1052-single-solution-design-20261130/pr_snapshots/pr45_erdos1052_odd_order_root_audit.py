#!/usr/bin/env python3
"""Exact finite audits for odd source orders in complete pure-2 root trees.

Standard library only.  Primality is established by complete trial division;
orders are certified by modular exponentiation and complete factorization.
The displayed trees are local source-compatible components, NOT automatically
complete source forests and NOT asserted to solve the balance equation (E).
The accompanying mathematical memo proves the general statements.
"""

from fractions import Fraction
from math import isqrt, prod


def valuation(n, p):
    assert n > 0
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def factor(n):
    assert n >= 1
    answer = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            answer[p] = answer.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        answer[n] = answer.get(n, 0) + 1
    return answer


def prime_mod_order_two(p):
    assert p > 2 and is_prime(p)
    order = p - 1
    for q in factor(p - 1):
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    assert pow(2, order, p) == 1
    assert all(pow(2, order // q, p) != 1 for q in factor(order))
    return order


def odd_mod_order_two(d):
    assert d > 1 and d % 2
    x = 2 % d
    out = 1
    while x != 1:
        x = 2 * x % d
        out += 1
        assert out <= d
    return out


def divisors(n):
    out = [1]
    for p, alpha in factor(n).items():
        out = [d * p**j for d in out for j in range(alpha + 1)]
    return sorted(out)


def uniform_delta(x):
    """The rational tail bound already proved in PR #44, equation (18c)."""
    assert x >= 3
    r = (x + 1).bit_length() - 1
    j = 0
    while 2 * 5 ** (j + 1) <= x + 1:
        j += 1
    assert 2**r <= x + 1 < 2 ** (r + 1)
    assert 2 * 5**j <= x + 1 < 2 * 5 ** (j + 1)
    return Fraction(2 * r * (j + 1), x) + Fraction(8 * (j + 1), x + 1) + Fraction(1, 5**j)


def pure_tree_audit(root, expected_vertices):
    """Verify complete child closure, primality, and unique supply locally."""
    visited = set()
    incoming = {}
    stack = [root]
    total_u = 0
    children = {}
    while stack:
        q = stack.pop()
        assert q not in visited, ("duplicate supplier", q)
        visited.add(q)
        assert q > 2 and q != 5 and is_prime(q)
        f = factor(q + 1)
        assert 5 not in f
        total_u += f.pop(2)
        assert all(exponent == 1 for exponent in f.values())
        children[q] = sorted(f)
        for p in f:
            assert p < q and p not in incoming
            incoming[p] = q
            stack.append(p)
    assert visited == set(expected_vertices)
    assert root not in incoming and len(incoming) == len(visited) - 1
    abundance = prod((Fraction(p + 1, p) for p in visited), start=Fraction(1))
    assert abundance == Fraction(2**total_u, root)
    leaves = sorted(q for q in visited if not children[q])
    for leaf in leaves:
        r = valuation(leaf + 1, 2)
        assert leaf == 2**r - 1 and is_prime(r)
    return children, leaves, total_u, abundance


def certify_source_root(g, expected_order):
    order = prime_mod_order_two(g)
    assert order == expected_order and order % 2 == 0
    a = order // 2
    t = valuation(a, 2)
    d = a // 2**t
    assert order == 2 ** (t + 1) * d
    assert (g - 1) % order == 0
    assert pow(2, a, g) == g - 1
    assert valuation(g + 1, 2) <= 2
    if t >= 1:
        assert valuation(g + 1, 2) == 1
    if t >= 2:
        assert valuation(g - 1, 2) >= t + 2
    return a, t, d


def main():
    print("Erdos 1052: odd source orders versus pure-2 tree structure")
    print("All finite prime/order certificates use exact integer arithmetic.")
    print("Local trees below are not asserted to be complete solutions of (E).")

    print("\n1. Unbroken Cunningham chains from Mersenne leaves")
    print("r | leaf | root | ord_root(2) | a | t | odd d | ord_d(2) | F(tree)")
    for r, order in [(3, 12), (5, 60), (13, 16380), (19, 1048572)]:
        leaf = 2**r - 1
        root = 2 * leaf - 1
        _, leaves, _, abundance = pure_tree_audit(root, [root, leaf])
        assert leaves == [leaf]
        a, t, d = certify_source_root(root, order)
        order_d = odd_mod_order_two(d)
        assert (leaf - 1) % d == 0
        assert (r - 1) % order_d == 0
        assert leaf >= 2 * d + 1
        print(r, leaf, root, order, a, t, d, order_d, abundance, sep=" | ")

    print("\n2. Exact odd-divisor transport along a terminal u=1 segment")
    transport_checks = 0
    for z in range(3, 100, 2):
        for h in range(7):
            root = 2**h * (z - 1) + 1
            for d in range(3, 100, 2):
                assert ((root - 1) % d == 0) == ((z - 1) % d == 0)
                transport_checks += 1
    print("Exact transport controls:", transport_checks)
    print("The general result follows because gcd(2^h,d)=1.")

    print("\n3. A unary reset blocks transport to the leaf")
    root = 7933
    children, leaves, total_u, abundance = pure_tree_audit(root, [31, 3967, 7933])
    a, t, d = certify_source_root(root, 7932)
    assert 3967 + 1 == 2**7 * 31
    assert 7933 + 1 == 2 * 3967
    assert d == 1983 and factor(d) == {3: 1, 661: 1}
    assert (3967 - 1) % 661 == 0 and (31 - 1) % 661 != 0
    assert (2**6 * 31 - 1) % 661 == 0
    print("31 -> 3967 = 2^7*31-1 -> 7933 = 2*3967-1")
    print("ord_7933(2)=7932=4*1983; 1983=3*661")
    print("source exponent a=", a, "; t=", t, "; U=", total_u, "; F=", abundance, sep="")
    print("661 divides root-1 and reset-1, but not Mersenne leaf 31-1.")

    print("\n4. Branching carries a large odd order using only small leaves")
    root = 55117
    children, leaves, total_u, abundance = pure_tree_audit(root, [7, 31, 127, 55117])
    a, t, d = certify_source_root(root, 6124)
    assert leaves == [7, 31, 127] and children[root] == leaves
    assert d == 1531 and is_prime(d)
    assert 7 * 31 * 127 - 1 == 18 * d
    assert all((leaf - 1) % d != 0 for leaf in leaves)
    print("55117+1 = 2*7*31*127")
    print("ord_55117(2)=6124=4*1531; 1531 is prime")
    print("7*31*127-1=27558=18*1531")
    print("source exponent a=", a, "; t=", t, "; U=", total_u, "; F=", abundance, sep="")
    print("1531 divides root-1 but divides none of 6,30,126.")

    print("\n5. Number of primitive-order classes carrying an odd prime q")
    for s in [3, 7, 3**2 * 5 * 7, 7**3 * 11**2]:
        ds = divisors(s)
        for q, alpha in factor(s).items():
            count = sum(d % q == 0 for d in ds)
            expected = alpha * len(divisors(s // q**alpha))
            assert count == expected
            print("s=", s, ", q=", q, ", alpha=", alpha, ", classes=", count, sep="")
    print("This count alone forces a pure root carrying q when it exceeds V_2")
    print("(with the stated Zsigmondy exception removed). For s=q the count is 1.")

    print("\n6. Prime odd part: fixed source roots and new order classes")
    class_checks = 0
    for t in range(3):
        fixed_source = 2 ** (2**t) + 1
        for q in [3, 5, 7]:
            a = 2**t * q
            source = 2**a + 1
            assert source % fixed_source == 0
            for g in factor(source):
                if g == 5:
                    continue
                order = prime_mod_order_two(g)
                assert order in [2 ** (t + 1), 2 ** (t + 1) * q]
                assert (fixed_source % g == 0) == (order == 2 ** (t + 1))
                if fixed_source % g:
                    assert order == 2 ** (t + 1) * q
                class_checks += 1
    print("Finite source-root order controls:", class_checks)

    print("\n7. Rational quantitative cutoff for the restricted shape")
    target = Fraction(5, 4)  # e=1 gives k=1,m=2; t=1 has empty Fermat closure.
    fixed_core = Fraction(1)
    ratio = target / fixed_core
    epsilon = (ratio - 1) / (ratio + 1)
    a_threshold, x = 4, 2048
    delta = uniform_delta(x)
    assert epsilon == Fraction(1, 9)
    assert Fraction(1, 2**a_threshold) <= epsilon
    assert delta < epsilon
    assert ratio / (1 + epsilon) == (ratio + 1) / 2
    assert Fraction(1, 1) / (1 - epsilon) == (ratio + 1) / 2
    assert Fraction(1, 1) / (1 - delta) < (ratio + 1) / 2
    print("Illustration t=1,e=1: fixed-core F=1, C2=5/4, epsilon=1/9")
    print("A=", a_threshold, ", X=", x, ", Delta(X)=", delta, sep="")
    print("The restricted all-u=1-chain shape therefore has q<1024.")
    for q in [1531, 10007]:
        delta_q = uniform_delta(2 * q)
        assert 0 < delta_q < 1
        print("For q=", q, ": F(U) < ", 1 / (1 - delta_q), sep="")
    print("Here U is the union of all complete pure chains with every edge u=1;")
    print("its upper bound is uniform in the number of those components.")

    print("\n8. Stronger direct O(1/q) bound from distinct leaf exponents")
    print("q | H=ord_q(2) | selected leaf exponents | F(U) | order upper bound | q/(q-1)")
    for q in [3, 5, 7, 11, 13, 19, 73]:
        h = prime_mod_order_two(q)
        assert h >= 2 and (2**h - 1) % q == 0
        chosen = [r for r in [3, 5, 13, 19] if (r - 1) % h == 0]
        leaves = [2**r - 1 for r in chosen]
        roots = [2 * leaf - 1 for leaf in leaves]
        vertices = [v for pair in zip(leaves, roots) for v in pair]
        assert len(vertices) == len(set(vertices))
        abundance = Fraction(1)
        product_denominator = Fraction(1)
        total_leaf_x = Fraction(0)
        for r, leaf, root in zip(chosen, leaves, roots):
            _, _, _, tree_f = pure_tree_audit(root, [leaf, root])
            order = prime_mod_order_two(root)
            assert order % q == 0
            assert (root - 1) % q == 0 and (leaf - 1) % q == 0
            x_leaf = Fraction(1, 2 ** (r - 1))
            assert tree_f == 1 / (1 - x_leaf + Fraction(1, 2 ** (r + 1)))
            assert tree_f < 1 / (1 - x_leaf)
            abundance *= tree_f
            product_denominator *= 1 - x_leaf
            total_leaf_x += x_leaf
        assert product_denominator >= 1 - total_leaf_x
        assert total_leaf_x < Fraction(1, 2**h - 1)
        bound_h = Fraction(2**h - 1, 2**h - 2)
        bound_q = Fraction(q, q - 1)
        assert 1 <= abundance < bound_h <= bound_q
        print(q, h, chosen, abundance, bound_h, bound_q, sep=" | ")

    sharp_q_cutoff = (ratio + 1) / (ratio - 1)
    assert sharp_q_cutoff == 9
    print("For t=1,e=1 the stronger all-U cutoff is q<9, replacing q<1024.")
    for q in [5, 7]:
        h = prime_mod_order_two(q)
        bound_h = Fraction(2**h - 1, 2**h - 2)
        source_upper = bound_h * (1 + Fraction(1, 2 ** (2 * q)))
        assert source_upper < ratio
        print("q=", q, " is excluded by order bound times source correction: ", source_upper, " < ", ratio, sep="")
    a, e, pset = 6, 1, [3, 7, 13]
    left = (2**a + 1) * (5**e + 1) * prod(p + 1 for p in pset)
    right = 2 ** (a + 1) * 5**e * prod(pset)
    assert left == right
    assert Fraction(16, 13) * (1 + Fraction(1, 2**6)) == ratio
    print("q=3 positive control: a=6,e=1,P={3,7,13} satisfies the full balance (E).")

    print("General direct reduction: R*(q-1)/(q*(1+2^(-a))) < F(B) <= R/(1+2^(-a)).")
    print("The same bound holds for a=2^t*w*q^alpha, fixed odd w, q not dividing w,")
    print("with the fixed core taken from 2^(2^t*w)+1; it is uniform in alpha.")

    print("\nPASS: all finite controls verified.")
    print("Proved conditional exclusion (see memo): with fixed e,t and a=2^t*q,")
    print("q prime tending to infinity, the new source components cannot ALL be")
    print("pure chains with every leaf-to-root edge u=1. Their leaves would all")
    print("escape to infinity and their total abundance would tend to 1.")
    print("More generally their union U has F(U)->1, so all limiting excess")
    print("must remain in components with a reset, a branch, or positive 5-budget.")
    print("No general bounded-e finiteness or H2 theorem is claimed.")


if __name__ == "__main__":
    main()
