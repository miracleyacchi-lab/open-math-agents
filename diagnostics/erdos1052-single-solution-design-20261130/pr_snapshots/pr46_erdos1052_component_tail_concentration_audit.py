#!/usr/bin/env python3
"""Exact finite controls for component-level concentration of forest products.

Standard library only. This audits the elementary arithmetic underlying the
proof memo; finite tests do not prove an infinite family of solutions.

The source forest is complete: every ordinary prime factor of p+1 is a child,
all ordinary prime factors are squarefree and have unique suppliers, and
ordinary primes exclude 2 and 5. Leaves have the form 2^u*5^v-1.

The inherited PR44 theorem is
  sum_{p in S,p>X} log(1+1/p) < Delta(X).
For marked components (at least one leaf <=X), the number is bounded by the
finite possible leaf set. For unmarked components all vertices exceed X.
At fixed X the unmarked contribution is small but need not tend to 1.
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


def prime_count(n):
    if n < 2:
        return 0
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p * p:n + 1:p] = b"\x00" * ((n - p * p) // p + 1)
    return sum(flags)


def delta(x):
    assert isinstance(x, int) and x >= 3
    r = (x + 1).bit_length() - 1
    j = 0
    while 2 * 5 ** (j + 1) <= x + 1:
        j += 1
    assert 2**r <= x + 1 < 2 ** (r + 1)
    assert 2 * 5**j <= x + 1 < 2 * 5 ** (j + 1)
    return (Fraction(2 * r * (j + 1), x)
            + Fraction(8 * (j + 1), x + 1) + Fraction(1, 5**j))


def allowed_leaves(x):
    """Enumerate all possible ordinary prime leaves <=x, with unique (u,v)."""
    answer = []
    smooth_count = 0
    five_power, v = 1, 0
    while 2 * five_power <= x + 1:
        two_power, u = 2, 1
        while two_power * five_power <= x + 1:
            leaf = two_power * five_power - 1
            if leaf >= 3:
                smooth_count += 1
            if leaf not in (2, 5) and is_prime(leaf):
                answer.append((leaf, u, v))
                if v == 0:
                    assert is_prime(u)
            two_power *= 2
            u += 1
        five_power *= 5
        v += 1
    answer.sort()
    assert len({p for p, _, _ in answer}) == len(answer)
    return answer, smooth_count


def component_count_bound(x, budget=None):
    leaves, _ = allowed_leaves(x)
    pure = sum(v == 0 for _, _, v in leaves)
    costs = sorted(v for _, _, v in leaves if v > 0)
    if budget is None:
        return len(leaves)
    assert budget >= 0
    used = 0
    mixed = 0
    for cost in costs:
        if used + cost > budget:
            break
        used += cost
        mixed += 1
    return pure + mixed


def complete_forest(roots):
    assert len(set(roots)) == len(roots)
    root_set = set(roots)
    nodes = {}
    supplier = {}
    pending = list(roots)
    while pending:
        p = pending.pop()
        assert p not in nodes, ("repeated vertex", p)
        assert p > 2 and p != 5 and is_prime(p)
        factors = factor(p + 1)
        u = factors.pop(2)
        v = factors.pop(5, 0)
        assert u >= 1 and all(a == 1 for a in factors.values())
        children = tuple(sorted(factors))
        nodes[p] = (u, v, children)
        assert p + 1 == 2**u * 5**v * prod(children)
        for child in children:
            assert child < p and child not in supplier and child not in root_set
            supplier[child] = p
            pending.append(child)
    components = []
    for root in roots:
        vertices = set()
        pending = [root]
        while pending:
            p = pending.pop()
            assert p not in vertices
            vertices.add(p)
            pending.extend(nodes[p][2])
        leaves = {p for p in vertices if not nodes[p][2]}
        assert leaves and min(vertices) in leaves
        u_total = sum(nodes[p][0] for p in vertices)
        v_total = sum(nodes[p][1] for p in vertices)
        abundance = prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))
        assert abundance == Fraction(2**u_total * 5**v_total, root)
        components.append((root, vertices, leaves, abundance))
    assert sum(len(c[1]) for c in components) == len(nodes)
    return nodes, components


def split_components(components, x):
    marked, unmarked = [], []
    for component in components:
        _, vertices, leaves, _ = component
        all_large_vertices = all(p > x for p in vertices)
        all_large_leaves = all(p > x for p in leaves)
        assert all_large_vertices == all_large_leaves
        (unmarked if all_large_leaves else marked).append(component)
    # This partition of the finite small-leaf set labels the marked components.
    blocks = [tuple(sorted(p for p in leaves if p <= x))
              for _, _, leaves, _ in marked]
    flattened = [p for block in blocks for p in block]
    assert all(blocks) and len(flattened) == len(set(flattened))
    anchors = [min(block) for block in blocks]
    assert len(anchors) == len(set(anchors))
    return marked, unmarked, tuple(sorted(blocks))


def main():
    print("ERDOS1052: exact component concentration audit")
    print("Finite controls are complete forests, not claimed solutions of (E).")

    roots_controls = [
        [3], [7, 31], [433], [55117],
        [433, 19, 79, 524287], [41, 79, 524287],
    ]
    tested = 0
    for roots in roots_controls:
        nodes, components = complete_forest(roots)
        total_f = prod((c[3] for c in components), start=Fraction(1))
        budget = sum(v for _, v, _ in nodes.values())
        for x in [3, 7, 31, 100, 10000, 1000000]:
            marked, unmarked, blocks = split_components(components, x)
            small_f = prod((c[3] for c in marked), start=Fraction(1))
            large_f = prod((c[3] for c in unmarked), start=Fraction(1))
            assert small_f * large_f == total_f
            assert len(marked) <= component_count_bound(x, budget)
            assert len(marked) <= component_count_bound(x)
            tail_reciprocal = sum((Fraction(1, p) for p in nodes if p > x),
                                  Fraction(0))
            bound = delta(x)
            assert tail_reciprocal < bound
            if bound < 1:
                assert 1 <= large_f < 1 / (1 - bound)
                assert total_f * (1 - bound) < small_f <= total_f
            tested += 1
    print("Complete-forest partition and reciprocal-tail controls:", tested)

    print("\nPossible prime leaves and sharper component counts")
    for x in [100, 10000, 1000000]:
        leaves, smooth = allowed_leaves(x)
        pure = sum(v == 0 for _, _, v in leaves)
        mixed = len(leaves) - pure
        r = (x + 1).bit_length() - 1
        assert pure <= prime_count(r)
        assert len(leaves) <= smooth
        print("X=", x, ", prime leaves=", len(leaves), ", pure=", pure,
              ", mixed=", mixed, ", smooth candidates=", smooth, sep="")
    leaves, smooth = allowed_leaves(1000000)
    assert len(leaves) == 25 and smooth == 90
    assert prime_count(1000000) == 78498
    assert sum(v == 0 for _, _, v in leaves) == 7
    print("All possible prime leaves <=10^6, written (leaf,u,v):")
    print(leaves)
    for budget in [0, 1, 2, 5, 10, 39, 42, 52]:
        print("V<=", budget, ": marked components<=",
              component_count_bound(1000000, budget), sep="")
    assert component_count_bound(1000000, 42) == 23
    positive_costs = sorted(v for _, _, v in leaves if v > 0)
    assert sum(positive_costs[:16]) == 40
    assert sum(positive_costs[:17]) == 45
    print("For V<=42, 16 positive-v leaves can fit the relaxed budget,")
    print("but 17 cost at least45; at most7+16=23 marked components.")

    print("\nExact rational certificate for a useful threshold")
    x = 1000000
    bound = delta(x)
    tail_upper = 1 / (1 - bound)
    assert bound == Fraction(5207004307, 12500012500000)
    assert tail_upper < Fraction(100042, 100000)
    ratio = Fraction(5, 4)
    assert tail_upper**2 < ratio
    q0 = 19
    lower = ratio * (1 - bound) * Fraction(q0 - 1, q0 + 1)
    assert lower**2 > ratio
    assert Fraction(1001, 1000)**25 < lower
    print("Delta(10^6)=", bound, sep="")
    print("1/(1-Delta)^2 <5/4: verified; hence exp(Delta)<sqrt(5/4).")
    print("If the PR45 lower bound holds, a>=q and q>=19,")
    print("then F(marked)>", lower, ">sqrt(5/4).")
    print("At most25 components implies one has F(component)>1.001.")

    print("\nFixed-X precision boundary")
    nodes, components = complete_forest([3, 524287])
    x = 10000
    marked, unmarked, blocks = split_components(components, x)
    small_f = prod((c[3] for c in marked), start=Fraction(1))
    large_f = prod((c[3] for c in unmarked), start=Fraction(1))
    total_f = small_f * large_f
    upper = 1 / (1 - delta(x))
    assert upper**2 < total_f
    assert small_f == Fraction(4, 3)
    assert large_f == Fraction(524288, 524287) > 1
    assert small_f**2 > total_f and small_f < total_f
    print("Constant forest {3,524287}, X=10000:")
    print("F(total)=", total_f, "; F(marked)=", small_f,
          "; F(unmarked)=", large_f, sep="")
    print("exp(Delta)<sqrt(F(total)), yet the fixed-X marked product")
    print("is strictly below the total limit. This is a forest-only control.")
    print("It does not refute the original equation or a source-dependent theorem.")

    print("\nPASS: all exact finite controls verified.")
    print("Proved precision: for each epsilon>0 choose X with Delta(X)<epsilon;")
    print("0<=log F(total)-log F(marked)<epsilon uniformly.")
    print("A single fixed X does not force the unmarked product to tend to1.")


if __name__ == "__main__":
    main()
