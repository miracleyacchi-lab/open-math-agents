#!/usr/bin/env python3
"""Exact finite attachment sets above bounded prime leaves.

A step called ordinary here has one child, zero five-adic valuation and u=1:
parent = 2*child-1.  The first other step on a leaf-to-source-root path must
attach to one of finitely many primes computed below.  This does not bound the
parent: its two-adic exponent or its other children can be unbounded.

All primality and stopping-composite claims use complete trial division.
The finite tables certify attachment points, not finiteness of source roots.
No solution of the full Erdos1052 balance is asserted by a local control.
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
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def order_two(p):
    assert p > 2 and is_prime(p)
    order = p - 1
    for q in factor(order):
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    assert pow(2, order, p) == 1
    assert all(pow(2, order // q, p) != 1 for q in factor(order))
    return order


def possible_leaves(cutoff):
    result = []
    v = 0
    while 2 * 5**v <= cutoff + 1:
        u = 1
        while 2**u * 5**v <= cutoff + 1:
            leaf = 2**u * 5**v - 1
            if leaf != 5 and is_prime(leaf):
                result.append((leaf, u, v))
            u += 1
        v += 1
    assert len({leaf for leaf, _, _ in result}) == len(result)
    return sorted(result)


def ordinary_prefix(leaf):
    """All permitted prime vertices before the first impossible ordinary step."""
    assert leaf != 5 and is_prime(leaf)
    out = [leaf]
    while True:
        nxt = 2 * out[-1] - 1
        if nxt == 5:
            return out, nxt, "excluded vertex 5"
        if not is_prime(nxt):
            return out, nxt, factor(nxt)
        out.append(nxt)


def check_path(leaf, multipliers):
    """The exact affine formula along a selected leaf-to-root path."""
    values = [leaf]
    K, B = 1, 0
    for A in multipliers:
        assert A >= 2 and A % 2 == 0
        values.append(A * values[-1] - 1)
        K, B = A * K, A * B + 1
        assert values[-1] == K * leaf - B
    return values, K, B


def main():
    X = 10**6
    leaves = possible_leaves(X)
    assert len(leaves) == 25
    all_attachment_points = set()
    pure_attachment_points = set()
    print("SMALL-LEAF ATTACHMENT AUDIT")
    print("X=1000000; complete prime-leaf enumeration:", len(leaves))
    print("leaf | u | v | all allowed ordinary-prefix vertices | stopping value")
    for leaf, u, v in leaves:
        chain, stop, obstruction = ordinary_prefix(leaf)
        steps = len(chain) - 1
        order = order_two(leaf)
        assert steps < order
        for i, p in enumerate(chain):
            assert p == 2**i * (leaf - 1) + 1
            assert p != 5 and is_prime(p)
        assert stop == 2 * chain[-1] - 1
        if isinstance(obstruction, dict):
            assert prod(p**exponent for p, exponent in obstruction.items()) == stop
            assert all(is_prime(p) for p in obstruction)
            assert sum(obstruction.values()) >= 2
        else:
            assert stop == 5
        if v == 0:
            assert order == u
            assert chain[-1] <= (leaf**2 + 1) // 2
            pure_attachment_points.update(chain)
        all_attachment_points.update(chain)
        print(leaf, u, v, chain, (stop, obstruction), sep=" | ")

    expected_pure = {3, 7, 13, 31, 61, 127, 8191, 16381,
                     131071, 524287, 1048573}
    assert pure_attachment_points == expected_pure
    assert len(all_attachment_points) == 41
    print("All possible first-exception child labels:", sorted(all_attachment_points))
    print("Count:", len(all_attachment_points))
    print("Pure-2 leaf first-exception child labels:", sorted(pure_attachment_points))
    print("Count:", len(pure_attachment_points))
    print("The parent itself is not bounded by this enumeration.")

    print("\nExact local source control with a prime odd source exponent:")
    # This complete pure-2 component has a fixed small leaf, and a branching root.
    root = 1777
    assert all(is_prime(p) for p in [root, 7, 127, 37])
    assert root + 1 == 2 * 7 * 127
    assert order_two(root) == 74
    assert pow(2, 37, root) == root - 1
    assert (7 * 127 - 1) % 37 == 0
    assert all((leaf - 1) % 37 != 0 for leaf in [7, 127])
    assert Fraction(1778, 1777) * Fraction(8, 7) * Fraction(128, 127) == Fraction(2048, 1777)
    print("1777 | 2^37+1; ord_1777(2)=74=2*37; t=0,q=37.")
    print("1777+1=2*7*127; F(tree)=2048/1777; complete local tree only.")
    print("From the small leaf 7, the first exceptional parent is the branching root.")
    print("37 divides 7*127-1, but not 7-1 or 127-1.")

    print("\nAffine path and odd-divisor transport controls:")
    count = 0
    # Different multipliers can encode resets, five-factors, or sibling products.
    # These rows test identities, not prime status or admissibility of every path.
    for leaf in [3, 7, 19, 31]:
        for multipliers in ([2], [2, 2], [8, 2], [10, 2, 4], [14, 2, 6]):
            values, K, B = check_path(leaf, multipliers)
            for q in [3, 5, 7, 11, 37, 661]:
                assert ((values[-1] - 1) % q == 0) == ((K * leaf - B - 1) % q == 0)
                count += 1
            assert values[-1] == K * leaf - B
    print("Exact path/congruence controls:", count)
    print("For A_i=2^u_i*5^v_i*product(siblings), root=K*leaf-B.")
    print("The root condition q | root-1 is q | K*leaf-B-1.")
    print("For the last exceptional vertex followed by ordinary steps,")
    print("q | w-1 iff 2^(u_w-1)*5^v_w*product(children) = 1 mod q.")
    print("The first exception above the leaf need not be this last exception.")
    print("PASS: all finite attachment and exact algebra controls verified.")
    print("No infinite prime family or general H2 exclusion is claimed.")


if __name__ == "__main__":
    main()
