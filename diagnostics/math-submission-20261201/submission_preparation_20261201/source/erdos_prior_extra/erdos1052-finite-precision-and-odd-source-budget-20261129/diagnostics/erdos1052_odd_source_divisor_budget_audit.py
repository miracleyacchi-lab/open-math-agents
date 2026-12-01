#!/usr/bin/env python3
"""Exact finite audits of the odd-exponent cyclotomic-budget theorem.

Only the standard library is used. These computations support the uniform
paper proof; they do not assert existence of solutions of equation (E).
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from random import Random


def sieve(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = b"\0" * (
                (limit - p * p) // p + 1
            )
    return [p for p, flag in enumerate(flags) if flag]


PRIMES = sieve(100_003)


@lru_cache(None)
def factors(n):
    answer = []
    for p in PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            answer.append((p, exponent))
    if n > 1:
        answer.append((n, 1))
    return tuple(answer)


def divisors(n):
    answer = [1]
    for p, exponent in factors(n):
        answer = [d * p**j for d in answer for j in range(exponent + 1)]
    return sorted(answer)


def mobius(n):
    f = factors(n)
    return 0 if any(e > 1 for _, e in f) else (-1) ** len(f)


def valuation(n, p):
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def order_two(p):
    order = p - 1
    for divisor, _ in factors(order):
        while order % divisor == 0 and pow(2, order // divisor, p) == 1:
            order //= divisor
    return order


def audit_false_identity():
    for k in range(101):
        minus = 2 ** (2 * k + 1) - 2 ** (k + 1) + 1
        plus = 2 ** (2 * k + 1) + 2 ** (k + 1) + 1
        assert minus * plus == 2 ** (4 * k + 2) + 1
        assert minus * plus != 2 ** (4 * k + 1) + 1
    print("Corrected factorization: 101 exact checks; k=1 gives 33 != 65.")


def audit_packets():
    packets = {}
    tested = squarefree_count = nonsquarefree_count = 0
    for d in range(1, 1002, 2):
        proper = [c for c in divisors(d) if c < d]
        denominator = prod(packets[c] for c in proper)
        quotient, remainder = divmod(2**d + 1, denominator)
        assert remainder == 0
        packets[d] = quotient
        if d == 1:
            assert quotient == 3
            continue

        fd = factors(d)
        rad = prod(p for p, _ in fd)
        h = d // rad
        degree = d
        for p, _ in fd:
            degree = degree // p * (p - 1)
        x = Q(1, 2**h)
        P = prod((1 + x**b) ** mobius(b) for b in divisors(rad))
        sign = (-1) ** len(fd)
        assert Q(quotient, 2**degree) == P**sign
        lower = (1 + x) * (1 - x**3 / (1 - x*x))
        assert lower <= P < 1 + x
        assert P > 1
        assert P - 1 >= x * (1 - x - x*x) / (1 - x)

        least_prime = fd[0][0]
        denominator_cap = (1 + x**least_prime) * (
            1 - x ** (least_prime + 2) / (1 - x*x)
        )
        assert denominator_cap > 1
        assert P / (1 + x) <= 1 / denominator_cap

        if h == 1:
            assert quotient % 8 == 3
            squarefree_count += 1
        else:
            assert h >= 3 and h % 2 == 1
            assert quotient % 8 == 1
            cap = 1 / (1 - Q(2, 3) * x)
            assert P - 1 >= Q(55, 56) * x
            assert cap - 1 <= Q(8, 11) * x
            assert P > cap
            assert 2 / P > Q(16, 9) > Q(16, 11)
            nonsquarefree_count += 1
        tested += 1
    print(
        f"Cyclotomic packets: {tested} exact checks (odd 3<=d<=1001); "
        f"squarefree={squarefree_count}, nonsquarefree={nonsquarefree_count}."
    )


def audit_source_residues():
    order_cases = positive_cases = 0
    for p in PRIMES:
        if p < 3 or p > 40_000:
            continue
        if valuation(order_two(p), 2) == 1:
            assert p % 8 in (1, 3)
            order_cases += 1
        if p % 8 == 3 and p % 3 == 1:
            ordinary_children = [q for q, _ in factors(p + 1) if q not in (2, 5)]
            if all(q % 3 == 1 for q in ordinary_children):
                assert valuation(p + 1, 2) == 2
                assert valuation(p + 1, 5) % 2 == 1
                positive_cases += 1
    print(
        f"Source residue lemma: {order_cases} primes with v2(ord_p(2))=1; "
        f"positive-five consequence checked in {positive_cases} eligible cases."
    )


@lru_cache(None)
def pure_tree(root):
    """Return the complete pure tree, excluding 3, or None if inadmissible."""
    if root in (2, 3, 5):
        return None
    odd_factors = [(p, e) for p, e in factors(root + 1) if p != 2]
    if any(p == 5 or e > 1 for p, e in odd_factors):
        return None
    nodes = {root}
    for child, _ in odd_factors:
        subtree = pure_tree(child)
        if subtree is None or nodes.intersection(subtree):
            return None
        nodes.update(subtree)
    return frozenset(nodes)


def audit_forest(nodes):
    children = {
        p: [q for q, _ in factors(p + 1) if q != 2] for p in nodes
    }
    parents = {}
    for parent, descendants in children.items():
        for child in descendants:
            assert child in nodes and child not in parents
            parents[child] = parent
            assert parent >= 2 * child - 1
    roots = nodes.difference(parents)
    leaves = [p for p in nodes if not children[p]]
    F = prod(Q(p + 1, p) for p in nodes)
    U = sum(valuation(p + 1, 2) for p in nodes)
    assert F == Q(2**U, prod(roots))

    selected_parent = {
        min(descendants): parent
        for parent, descendants in children.items()
        if descendants
    }
    visited = set()
    upper = Q(1)
    for leaf in leaves:
        r = valuation(leaf + 1, 2)
        assert leaf + 1 == 2**r
        assert r >= 3 and r % 2 == 1
        path = [leaf]
        while path[-1] in selected_parent:
            path.append(selected_parent[path[-1]])
        assert visited.isdisjoint(path)
        visited.update(path)
        for i, p in enumerate(path):
            assert p >= 2**i * (leaf - 1) + 1
        path_product = prod(Q(p + 1, p) for p in path)
        n = len(path) - 1
        exact_cap = Q(2**n * (leaf + 1), 2**n * (leaf - 1) + 1)
        assert path_product <= exact_cap < Q(leaf + 1, leaf - 1)
        upper *= Q(leaf + 1, leaf - 1)
    assert visited == nodes
    assert F < upper < Q(16, 11)
    return len(roots), len(leaves)


def audit_actual_pure_forests():
    trees = [(p, pure_tree(p)) for p in PRIMES if 7 <= p <= 100_000]
    trees = [(p, nodes) for p, nodes in trees if nodes is not None]
    for _, nodes in trees:
        audit_forest(nodes)

    branching = pure_tree(433)
    assert branching == frozenset((7, 31, 433))
    assert prod(Q(p + 1, p) for p in branching) == Q(512, 433)

    rng = Random(1052)
    forest_count = 0
    maximum_roots = maximum_leaves = 0
    for _ in range(200):
        pool = trees[:]
        rng.shuffle(pool)
        nodes = set()
        for _, candidate in pool:
            if rng.randrange(3) == 0 and nodes.isdisjoint(candidate):
                nodes.update(candidate)
        if nodes:
            roots, leaves = audit_forest(frozenset(nodes))
            maximum_roots = max(maximum_roots, roots)
            maximum_leaves = max(maximum_leaves, leaves)
            forest_count += 1
    print(
        f"Actual prime forests: {len(trees)} complete pure trees with roots<=100000; "
        f"{forest_count} disjoint forest samples; max roots={maximum_roots}, "
        f"max leaves={maximum_leaves}."
    )
    print("Branching check: 433 -> {7,31}, exact product=512/433 < 16/11.")


def audit_prime_powers_and_profiles():
    cases = 0
    for p in PRIMES:
        if p < 3:
            continue
        if p > 31:
            break
        for j in (2, 3):
            m = p ** (j - 1)
            numerator = 2 ** (p*m) + 1
            denominator = 2**m + 1
            N, remainder = divmod(numerator, denominator)
            assert remainder == 0
            x = Q(1, 2**m)
            source_F = Q(2 ** ((p - 1) * m), N)
            assert source_F == (1 + x) / (1 + x**p)
            chain_cap = 1 / (1 - Q(2, 3) * x)
            assert 1 - 2*x > 3 * x ** (p - 1)
            assert source_F > chain_cap
            cases += 1
    profiles = 0
    for r in range(1, 6):
        for exponents in product(range(1, 7), repeat=r):
            number_divisors = prod(alpha + 1 for alpha in exponents)
            assert number_divisors >= 1 + sum(exponents)
            profiles += 1
    print(
        f"Higher prime-power source/leaf separation: {cases} exact checks; "
        f"divisor-vs-Omega inequality: {profiles} exponent profiles."
    )


def audit_even_exponent_leaf_obstruction():
    cases = 0
    for t in range(1, 6):
        for d in range(3, 102, 2):
            fd = factors(d)
            rad = prod(p for p, _ in fd)
            h = d // rad
            M = 2**t * h
            x = Q(1, 2**M)
            P = prod((1 + x**b) ** mobius(b) for b in divisors(rad))
            no_required_leaf_cap = 1 / (1 - x / 3)
            assert P - 1 >= Q(11, 12) * x
            assert no_required_leaf_cap - 1 <= Q(4, 11) * x
            assert P > no_required_leaf_cap
            assert 2 / P > Q(8, 5) > Q(16, 11)
            cases += 1
    print(
        f"Conditional general-t forced-Mersenne-leaf obstruction: "
        f"{cases} exact normalized-packet checks (1<=t<=5, odd3<=d<=101)."
    )


def main():
    audit_false_identity()
    audit_packets()
    audit_source_residues()
    audit_actual_pure_forests()
    audit_prime_powers_and_profiles()
    audit_even_exponent_leaf_obstruction()
    print("PASS: all exact finite audits completed.")
    print(
        "Uniform paper theorem under(E), odd a: every d|a,d>1 has K_d>=1; "
        "d(a)<=k+1 and Omega(a)<=k. No fixed-e finiteness claim is made."
    )


if __name__ == "__main__":
    main()
