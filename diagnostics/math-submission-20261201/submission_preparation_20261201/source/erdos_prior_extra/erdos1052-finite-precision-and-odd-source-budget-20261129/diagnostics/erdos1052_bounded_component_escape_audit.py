#!/usr/bin/env python3
"""Exact controls for bounded-size components with growing source labels.

Standard library only.  All primes in this audit are proved by complete trial
division.  The displayed components are complete local prime trees whose roots
divide a suitable 2^a+1.  They are NOT asserted to be complete source forests or
solutions of the original balance.

The finite controls do not prove an infinite family of prime trees.  In
particular, they do not disprove a possible number-theoretic finiteness theorem.
They expose why bounded vertex count is not a bound on the integer labels u_p.

General deductions proved in the accompanying note:
  F(T_g)=2^U 5^V/g, so g < 2^U 5^V.
  With at most N vertices, v5 budget <=E, and every u_p<=H,
  g < 2^(NH) 5^E.  Thus a growing root with bounded N,E forces max(u_p)->infinity.
  A prime dividing 2^a+1 has v2(g+1)<=2, and this is 1 when a is even.
  Bounded-size component sequences have finite local limits after a subsequence;
  escaping parents can disconnect them.  They need not produce infinite chains.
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
    assert n >= 1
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


def valuation(n, p):
    assert n > 0 and p >= 2
    out = 0
    while n % p == 0:
        out += 1
        n //= p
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


def complete_tree(root):
    """Return the complete local closure, rejecting ordinary-square/collision."""
    vertices = set()
    children, us, vs, parents = {}, {}, {}, {}
    todo = [root]
    while todo:
        p = todo.pop()
        assert p > 2 and p != 5 and is_prime(p)
        assert p not in vertices, ("collision", p)
        vertices.add(p)
        factors = factor(p + 1)
        us[p] = factors.pop(2)
        vs[p] = factors.pop(5, 0)
        assert all(power == 1 for power in factors.values())
        children[p] = tuple(sorted(factors))
        for child in children[p]:
            assert child < p and child not in parents
            parents[child] = p
            todo.append(child)
    assert root not in parents and len(parents) == len(vertices) - 1
    leaves = tuple(sorted(p for p in vertices if not children[p]))
    abundance = prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))
    u_total, v_total = sum(us.values()), sum(vs.values())
    assert abundance == Fraction(2**u_total * 5**v_total, root)
    assert abundance > 1
    assert root < 2**u_total * 5**v_total
    assert root < 2 ** (len(vertices) * max(us.values())) * 5**v_total
    return vertices, children, leaves, us, vs, abundance


def prime_odd_part_controls():
    print("1. Exact source order 4q with q prime: complete local pure-2 trees")
    print("g | q | a=2q | vertices | leaves | U | max u | F(T)")
    data = [
        (733, 61, 4, (3,)),
        (9133, 761, 7, (3, 7)),
        (76333, 6361, 7, (3, 7)),
        (580093, 48341, 7, (3, 7)),
        (15493, 1291, 4, (31, 127)),
        (55117, 1531, 4, (7, 31, 127)),
    ]
    for g, q, count, expected_leaves in data:
        assert is_prime(q)
        vertices, children, leaves, us, vs, abundance = complete_tree(g)
        assert len(vertices) == count and leaves == expected_leaves
        assert sum(vs.values()) == 0
        assert order_two(g) == 4 * q
        assert pow(2, 2 * q, g) == g - 1
        assert pow(2, 4, g) != 1
        assert valuation(2 * q, 2) == 1 and us[g] == 1
        print(g, q, 2*q, count, leaves, sum(us.values()), max(us.values()),
              abundance, sep=" | ")
    print("The three 7-vertex controls retain exactly the same leaves {3,7}.")
    print("These are finite controls, not an asserted unbounded prime family.")


def fixed_shape_reset_controls():
    print("\n2. Same three-vertex shape and fixed leaf 31; the internal u changes")
    for u, expected_root, expected_order in [
        (7, 7933, 7932),
        (13, 507901, 507900),
    ]:
        leaf = 31
        x = 2**u * leaf - 1
        g = 2*x - 1
        assert g == expected_root
        vertices, children, leaves, us, vs, abundance = complete_tree(g)
        assert vertices == {31, x, g} and leaves == (31,)
        assert children[g] == (x,) and children[x] == (31,)
        assert us[x] == u and us[g] == 1
        assert sum(vs.values()) == 0
        assert order_two(g) == expected_order
        a = expected_order // 2
        assert valuation(a, 2) == 1 and pow(2, a, g) == g - 1
        assert g == 2 ** (u + 1) * leaf - 3
        assert abundance == Fraction(2 ** (u + 6), g)
        assert abundance - Fraction(32, 31) == Fraction(96, 31 * g)
        print("u=", u, "; leaf=", leaf, "; x=", x, "; g=", g,
              "; ord=", expected_order, "; F=", abundance, sep="")
    print("Their minimal source odd parts are composite; no a=2q claim is made here.")
    print("Conditional form: if x=2^u*31-1 and g=2x-1 are prime (u>=2),")
    print("then g=5 mod 8 and 2^((g-1)/2)=-1 mod g; source t=1 follows.")
    print("Infinitely many such prime pairs are NOT proved or assumed.")
    print("Exact identity: F(T_u)=32/31+96/(31*g_u).")
    print("If a prime subsequence with u->infinity existed, its local limit")
    print("would be the single leaf31 with rational product32/31, not an infinite chain.")


def fixed_leaf_prime_odd_part_parameter():
    print("\n3. Four-vertex parameterization with fixed leaf 3 and a=2q control")
    u = 4
    base = 23
    x = 2**u * base - 1
    g = 2*x - 1
    q = (base * 2 ** (u-1) - 1) // 3
    assert 3*q == base * 2 ** (u-1) - 1
    assert (q, x, g) == (61, 367, 733)
    assert all(is_prime(p) for p in [3, 23, q, x, g])
    assert 23 + 1 == 2**3 * 3
    assert x + 1 == 2**u * 23 and g+1 == 2*x
    assert pow(2, 2*q, g) == g-1 and pow(2, 4, g) != 1
    print("3 -> 23 -> 367 -> 733, u-values at nonleaves: 3,4,1")
    print("q=61, ord_733(2)=244=4q, so 733 divides 2^122+1.")
    print("For general even u, the same formula leaves u free algebraically.")
    print("Primality of q,x,g and the order condition are separate requirements.")
    print("No infinite family satisfying these requirements is asserted.")
    # The tempting full-order q,2q+1,4q+1 pattern is ruled out modulo3.
    for q0 in range(5, 5000, 2):
        if not is_prime(q0):
            continue
        assert (2*q0+1) % 3 == 0 or (4*q0+1) % 3 == 0
    print("Rejected shortcut: q,2q+1,4q+1 cannot all be prime for q>3.")


def root_exponent_controls():
    print("\n4. All small source-compatible prime roots have bounded root u")
    checked = 0
    for g in range(3, 5001, 2):
        if not is_prime(g):
            continue
        order = order_two(g)
        if order % 2:
            continue
        a = order // 2
        assert pow(2, a, g) == g-1
        assert g % 8 != 7
        assert valuation(g+1, 2) <= 2
        if a % 2 == 0:
            assert valuation(g+1, 2) == 1
        checked += 1
    print("Prime roots <=5000 with even order checked:", checked)
    print("General proof: g=7 mod8 makes 2 a quadratic residue of odd order;")
    print("if a is even, ord_g(2) is divisible4, so g=1 mod4 and v2(g+1)=1.")


def bounded_label_inequality_controls():
    print("\n5. Exact quantitative distinction: vertex count versus labels")
    for g in [733, 9133, 76333, 580093, 15493, 55117]:
        vertices, _, leaves, us, vs, abundance = complete_tree(g)
        n, h, v = len(vertices), max(us.values()), sum(vs.values())
        assert g < 2 ** sum(us.values()) * 5**v <= 2**(n*h) * 5**v
        print("g=", g, ", N=", n, ", H=", h, ", V=", v,
              ": g < 2^U*5^V <= 2^(N*H)*5^V", sep="")
    print("Therefore bounded N and bounded V with g->infinity force max u->infinity.")
    print("If ALL leaves are bounded, the growing u must be an internal reset.")
    print("One bounded leaf alone does not bound the other leaf exponents.")


def main():
    print("ERDOS1052: bounded-component label-escape audit")
    print("Every displayed prime and order is certified by exact finite arithmetic.")
    prime_odd_part_controls()
    fixed_shape_reset_controls()
    fixed_leaf_prime_odd_part_parameter()
    root_exponent_controls()
    bounded_label_inequality_controls()
    print("\nPASS: all exact finite checks passed.")
    print("No infinite prime family, general fixed-e finiteness, or H2 proof is claimed.")


if __name__ == "__main__":
    main()
