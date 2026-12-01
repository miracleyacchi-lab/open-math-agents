#!/usr/bin/env python3
"""Exact finite controls for branching in a pure-2 prime tree.

Python standard library only.  No probable-prime tests, unproved prime tables,
floating-point decisions, or network requests occur in this audit.

A control is a complete single prime tree, not a solution of the original
Erdos-1052 equation: the other prime factors of the huge source are not supplied.

Large node primality uses the following elementary n+1 certificate.  For odd
n > 1, require gcd(2D,n)=1 and work in R_n = (Z/nZ)[T]/(T*T-D).  A norm-one
element z satisfies z**(n+1) = 1 and, for every
prime q dividing the fully factored n+1,
    gcd(Re(z**((n+1)/q))-1, Im(z**((n+1)/q)), n) = 1.
For every prime p dividing n, reduction of z lies in the norm-one unit group.
The displayed gcd ensures that reduction of every tested smaller power is not
the identity.  As its order divides n+1, its order is therefore exactly n+1.
If D is a square mod p the quadratic algebra splits as F_p x F_p and this
norm-one group has p-1 elements.  Otherwise it is F_(p^2), whose norm-one group
has p+1 elements.  Thus n+1 <= p+1, so p >= n.  Since p divides n, p=n and n
is prime.  Every prime factor used in a certificate is certified recursively.
The one auxiliary large order factor uses a standard n-1 Lucas certificate,
also checked recursively.  Deliberately invalid certificates are rejected.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt, prod


X = 260046847
Y = 1267640928821672484463305555967
G = 659292053336454709702678194053600772097
Q = 60502359524591

# z is generated from (D, c) as
# ((c*c+D)/(c*c-D), 2*c/(c*c-D)) modulo n, which has norm one.
NPLUS1 = {
    X: (3, 1, {2: 23, 31: 1}),
    Y: (3, 1, {2: 83, 131071: 1}),
    G: (5, 4, {2: 1, X: 1, Y: 1}),
}
NMINUS1 = {
    Q: (19, {2: 1, 5: 1, 37: 1, 79: 1, 199: 1, 227: 1, 45821: 1}),
}
CERTIFIED = set()
CERTIFICATE_LOG = []


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def valuation(n, p):
    require(n > 0 and p > 1, "valuation domain")
    value = 0
    while n % p == 0:
        n //= p
        value += 1
    return value


def quadratic_mul(z, w, D, n):
    a, b = z
    c, d = w
    return ((a*c + D*b*d) % n, (a*d + b*c) % n)


def quadratic_pow(z, exponent, D, n):
    out = (1, 0)
    while exponent:
        if exponent & 1:
            out = quadratic_mul(out, z, D, n)
        z = quadratic_mul(z, z, D, n)
        exponent >>= 1
    return out


def factor_product(factors):
    return prod(p ** exponent for p, exponent in factors.items())


def verify_nplus1_certificate(n, D, z, factors):
    require(n > 1 and gcd(2*D, n) == 1, "quadratic certificate domain")
    require(all(exponent >= 1 for exponent in factors.values()), "positive exponents")
    require(factor_product(factors) == n+1, "n+1 factorization")
    for q in factors:
        certify_prime(q)
    require((z[0]*z[0]-D*z[1]*z[1]) % n == 1, "norm one")
    require(quadratic_pow(z, n+1, D, n) == (1, 0), "full group power")
    for q in factors:
        a, b = quadratic_pow(z, (n+1)//q, D, n)
        require(gcd(a-1, b, n) == 1, f"n+1 certificate q={q}")


def certify_prime(n):
    if n in CERTIFIED:
        return
    require(n >= 2, "prime domain")
    if n < 1_000_000:
        require(n == 2 or n % 2 != 0, f"composite even n={n}")
        require(all(n % d != 0 for d in range(3, isqrt(n)+1, 2)),
                f"trial division failed for n={n}")
        CERTIFIED.add(n)
        return
    if n in NPLUS1:
        D, c, factors = NPLUS1[n]
        denominator = (c*c-D) % n
        require(gcd(denominator, n) == 1, "invertible parametrization")
        inverse = pow(denominator, -1, n)
        z = ((c*c+D)*inverse % n, 2*c*inverse % n)
        verify_nplus1_certificate(n, D, z, factors)
        CERTIFICATE_LOG.append((n, "n+1", D, c))
    elif n in NMINUS1:
        witness, factors = NMINUS1[n]
        require(factor_product(factors) == n-1, "n-1 factorization")
        for q in factors:
            certify_prime(q)
        require(pow(witness, n-1, n) == 1, "Lucas full power")
        for q in factors:
            require(gcd(pow(witness, (n-1)//q, n)-1, n) == 1,
                    f"Lucas certificate q={q}")
        CERTIFICATE_LOG.append((n, "n-1", witness))
    else:
        raise AssertionError(f"Missing exact primality certificate for {n}")
    CERTIFIED.add(n)


def certify_order(base, p, factors):
    certify_prime(p)
    order = factor_product(factors)
    for q in factors:
        certify_prime(q)
    require(pow(base, order, p) == 1, "order full power")
    for q in factors:
        require(pow(base, order//q, p) != 1, f"exact-order check q={q}")
    return order


def certify_tree(root, tree):
    """tree[q] = (u_q, tuple(children)); verify every supplied vertex."""
    parents = {q: [] for q in tree}
    for q, (u, children) in tree.items():
        certify_prime(q)
        require(q % 2 == 1 and q != 5 and u >= 1, "ordinary pure-2 node")
        require(len(set(children)) == len(children), "no repeated child")
        require(q+1 == 2**u * prod(children), "complete successor factorization")
        require(valuation(q+1, 5) == 0, "zero 5-budget")
        for child in children:
            require(child in tree and child < q, "strictly descending child")
            parents[child].append(q)
    require(parents[root] == [], "root has no parent")
    require(all(len(parent_list) == 1 for q, parent_list in parents.items()
                if q != root), "each non-root has exactly one parent")
    reachable = set()
    todo = [root]
    while todo:
        q = todo.pop()
        if q not in reachable:
            reachable.add(q)
            todo.extend(tree[q][1])
    require(reachable == set(tree), "tree is connected")
    U = sum(u for u, _ in tree.values())
    F = prod((Fraction(q+1, q) for q in tree), start=Fraction(1))
    require(F == Fraction(2**U, root), "tree telescoping identity")
    leaves = [q for q, (_, children) in tree.items() if not children]
    require(len(leaves) == 1 + sum(len(children)-1 for _, children in tree.values()
                                  if len(children) >= 2), "leaf count")
    return U, F, leaves


def main():
    print("EXACT PURE-2 BRANCHING AUDIT")
    print("Controls concern single source-compatible components, not full solutions.")

    small = {433: (1, (7, 31)), 7: (3, ()), 31: (5, ())}
    U0, F0, leaves0 = certify_tree(433, small)
    order0 = certify_order(2, 433, {2: 3, 3: 2})
    require(order0 == 72 and pow(2, 36, 433) == 432, "small source")
    print("\nSmall control: root=433, a=36, t=2")
    print("433+1 = 2*7*31; leaves =", leaves0)
    print("v2(root-1) =", valuation(432, 2), "; ord_root(2) =", order0)
    print("U =", U0, "; F =", F0)

    tree = {
        G: (1, (X, Y)),
        X: (23, (31,)),
        Y: (83, (131071,)),
        31: (5, ()),
        131071: (17, ()),
    }
    U, F, leaves = certify_tree(G, tree)
    order_factors = {2: 21, 3: 2, 101: 1, 1153: 1, 666353: 1, 930011: 1, Q: 1}
    order = certify_order(2, G, order_factors)
    a = order//2
    t = valuation(a, 2)
    s = a//2**t
    require(order == (G-1)//8 and a == (G-1)//16, "exact order formula")
    require(pow(2, a, G) == G-1, "g divides source 2^a+1")
    require(t == 20 and valuation(G-1, 2) == 24, "high source valuation")
    require(all(q % 3 == 1 for q in tree), "all nodes are 1 mod 3")
    require(valuation(X-1, 2) == valuation(Y-1, 2) == 1, "both child valuations reset")
    require(s % Q == 0 and (G-1) % Q == 0, "large odd order factor")
    require((X*Y) % Q == 1 and X % Q != 1 and Y % Q != 1, "multiplicative cancellation")
    require(all((leaf-1) % Q != 0 for leaf in leaves),
            "large odd divisor does not transfer to leaf minus one")
    require(all(pow(2, r-1, Q) != 1 for r in (5, 17)),
            "ord_Q(2) does not divide either leaf exponent minus one")

    print("\nHigh control: pure tree with 5 vertices and 2 leaves")
    for q, (u, children) in tree.items():
        print(f"{q}+1 = 2^{u} * {list(children)}")
    print("g =", G)
    print("a =", a)
    print("t = v2(a) =", t)
    print("s = a/2^t =", s)
    print("ord_g(2) =", order, "= 2a = (g-1)/8")
    print("order factorization =", order_factors)
    print("pow(2, a, g) = g-1: verified")
    print("v2(g-1) =", valuation(G-1, 2))
    print("v2(x-1) = v2(y-1) = 1: verified")
    print("Root is branching; terminal unary Cunningham run has length zero.")
    print("All five nodes are 1 mod 3; total v5(q+1) = 0.")
    print("Leaves =", leaves)
    print("Total U =", U)
    print("F = 2^U/g =", F)
    with localcontext() as ctx:
        ctx.prec = 32
        print("F decimal =", Decimal(F.numerator)/Decimal(F.denominator))
    print("Large odd source factor Q =", Q)
    print("x mod Q =", X % Q, "; y mod Q =", Y % Q)
    print("xy mod Q = 1, but neither child is 1 mod Q: verified")
    print("Q divides neither leaf minus one (30, 131070): verified")
    print("ord_Q(2) divides neither leaf exponent minus one (4, 16): verified")
    print("\nLarge exact primality certificates:")
    for record in CERTIFICATE_LOG:
        print(record)
    D, c, factors = NPLUS1[G]
    inverse = pow(c*c-D, -1, G)
    z = ((c*c+D)*inverse % G, 2*c*inverse % G)
    bad_factors = dict(factors)
    bad_factors[2] += 1
    negative_controls = [
        ("wrong factorization", D, z, bad_factors),
        ("identity with deficient order", D, (1, 0), factors),
        ("zero norm", D, (0, 0), factors),
        ("noninvertible discriminant", G, z, factors),
    ]
    for label, bad_D, bad_z, bad_factors in negative_controls:
        try:
            verify_nplus1_certificate(G, bad_D, bad_z, bad_factors)
        except AssertionError:
            print("Rejected invalid certificate:", label)
        else:
            raise AssertionError(f"Invalid certificate accepted: {label}")
    print("\nAll checks passed using exact integer arithmetic.")
    print("This does not assert that all factors of either source can be supplied.")


if __name__ == "__main__":
    main()
