#!/usr/bin/env python3
"""Exact finite controls for the uniform tail of complete successor forests.

The proof, not finite testing, gives a bound uniform in all forest sizes,
all 5-adic budgets, and all root/leaf counts. No assumption about the
number of Mersenne primes is made. The examples below satisfy the forest
conditions, but are not claimed to solve the original balance (E).
Standard-library integers and Fractions only; Decimal is for display.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def floor_log(n, base):
    assert n >= 1 and base >= 2
    r, power = 0, 1
    while power * base <= n:
        power *= base
        r += 1
    assert power <= n < power * base
    return r


def tail_bound(X):
    assert isinstance(X, int) and X >= 3
    R = (X + 1).bit_length() - 1
    J = floor_log((X + 1) // 2, 5)
    Us = [((X + 1) // 5**v).bit_length() - 1 for v in range(J + 1)]
    assert all(1 <= U <= R for U in Us)
    count = sum(Us) - 1  # Exclude N=2, which would give leaf 1.
    sharp = F(2 * count, X)
    sharp += sum((F(4, 5**v * 2**U) for v, U in enumerate(Us)), F())
    sharp += F(1, 5**J)
    coarse = F(2 * R * (J + 1), X) + F(8 * (J + 1), X + 1) + F(1, 5**J)
    assert 0 < sharp < coarse
    assert F(1, 5**J) < F(10, X + 1)
    return R, J, Us, count, sharp, coarse


def audit_smooth_cutoffs(X):
    R, J, Us, count, sharp, coarse = tail_bound(X)
    pairs = [(u, v) for v in range(J + 1) for u in range(1, R + 1)
             if 4 <= 2**u * 5**v <= X + 1]
    assert len(pairs) == count
    assert len({2**u * 5**v for u, v in pairs}) == count
    assert count <= R * (J + 1)
    for v, U in enumerate(Us):
        assert 5**v * 2**U <= X + 1 < 5**v * 2**(U + 1)
        total = F(4, 5**v * 2**U)
        partial = sum((F(4, 5**v * 2**u) for u in range(U + 1, U + 17)), F())
        remainder = F(4, 5**v * 2**(U + 16))
        assert partial + remainder == total < F(8, X + 1)
    assert 2 * 5**(J + 1) > X + 1
    vertical_partial = sum((F(4, 5**v) for v in range(J + 1, J + 13)), F())
    assert vertical_partial + F(1, 5**(J + 12)) == F(1, 5**J)
    assert sum((F(1, 2**u) for u in range(1, 17)), F()) + F(1, 2**16) == 1


def complete_forest(roots):
    roots = set(roots)
    assert roots and all(prime(q) and q not in (2, 5) for q in roots)
    children, parent = {}, {}
    pending = list(roots)
    while pending:
        q = pending.pop()
        if q in children:
            continue
        factors = factor(q + 1)
        ordinary = {p: exponent for p, exponent in factors.items() if p not in (2, 5)}
        if any(exponent != 1 for exponent in ordinary.values()):
            raise ValueError('ordinary-prime square supply')
        children[q] = set(ordinary)
        for p in ordinary:
            if p in roots or p in parent:
                raise ValueError('duplicate ordinary-prime supply')
            parent[p] = q
            assert 2 * p <= q + 1 and p < q
            pending.append(p)
    assert set(children) == roots | set(parent)
    return children


def chains_from_leaves(children):
    # At every nonleaf, retain exactly one child edge.
    selected_parent = {min(ch): q for q, ch in children.items() if ch}
    assert len(selected_parent) == sum(bool(ch) for ch in children.values())
    leaves = sorted(q for q, ch in children.items() if not ch)
    chains = []
    for leaf in leaves:
        chain = [leaf]
        while chain[-1] in selected_parent:
            chain.append(selected_parent[chain[-1]])
        chains.append(chain)
    covered = [q for chain in chains for q in chain]
    assert len(set(covered)) == len(covered) == len(children)
    assert set(covered) == set(children)
    return leaves, chains


def audit_forest(roots, cutoffs):
    children = complete_forest(roots)
    leaves, chains = chains_from_leaves(children)
    for leaf, chain in zip(leaves, chains):
        factors = factor(leaf + 1)
        assert set(factors) <= {2, 5} and factors.get(2, 0) >= 1
        N = leaf + 1
        assert N >= 4 and F(2, N - 2) <= F(4, N)
        assert sum((F(1, q) for q in chain), F()) < F(2, leaf - 1)
        for i, q in enumerate(chain):
            assert q >= 2**i * (leaf - 1) + 1
        for X in cutoffs:
            tail = [q for q in chain if q > X]
            if tail:
                assert tail[0] - 1 >= X
                assert sum((F(1, q) for q in tail), F()) < F(2, X)
    for X in cutoffs:
        _, _, _, _, sharp, coarse = tail_bound(X)
        tail = [p for p in children if p > X]
        reciprocal_tail = sum((F(1, p) for p in tail), F())
        assert reciprocal_tail < sharp < coarse
        if coarse < 1:
            product_tail = prod((F(p + 1, p) for p in tail), start=F(1))
            assert product_tail < 1 / (1 - coarse)
    return {'roots': sorted(roots), 'vertices': len(children), 'leaves': leaves}


def decimal_string(value):
    with localcontext() as context:
        context.prec = 18
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def main():
    cutoffs = [3, 4, 8, 9, 10, 24, 25, 31, 49, 99, 124, 249,
               999, 10**4, 10**6, 10**12]
    for X in cutoffs:
        audit_smooth_cutoffs(X)
    examples = [(3,), (41,), (307,), (307, 73, 31, 79, 199, 1249, 8191)]
    forest_rows = [audit_forest(roots, cutoffs) for roots in examples]
    # Each rejected control violates a hypothesis needed for the proof.
    for invalid in [(17,), (347,), (3, 11)]:
        try:
            complete_forest(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid forest was not rejected')
    table = []
    for X in [10, 100, 1000, 10**4, 10**6, 10**12]:
        R, J, _, count, sharp, coarse = tail_bound(X)
        table.append({'X': X, 'R': R, 'J': J, 'small_leaf_candidates': count,
                      'sharp_bound': decimal_string(sharp),
                      'coarse_bound': decimal_string(coarse)})
    epsilon = tail_bound(10**6)[-1]
    assert epsilon == F(5207004307, 12500012500000)
    assert 1 / (1 - epsilon) < F(100042, 100000)
    print(json.dumps({'forest_controls': forest_rows, 'tail_bounds': table,
                      'X_1000000_exact_coarse_bound': str(epsilon),
                      'X_1000000_product_tail_less_than': '1.00042'}, indent=2))
    print('S_UNIT_LEAF_CUTOFFS_AND_GEOMETRIC_SUMS_ACCEPTED')
    print('LEAF_CHAIN_PARTITIONS_AND_UNIFORM_TAIL_CONTROLS_ACCEPTED')
    print('NO_MERSENNE_INFINITUDE_OR_FINITE_FIVE_BUDGET_ASSUMPTION')
    print('FINITE_AUDIT_SUPPORTS_PROOF_NOT_GENERAL_H2')


if __name__ == '__main__':
    main()
