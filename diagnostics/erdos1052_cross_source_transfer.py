#!/usr/bin/env python3
"""Exact regression for the universal cross-source transfer theorem.

The accompanying note supplies the proofs for all positive a,e. These
finite computations are regression checks, not a proof of H2 or of its
missing uniform upper bound for a. No floating point, third-party
dependency, or probable-prime oracle is used.
"""
from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod


@lru_cache(None)
def factor(n):
    assert n >= 1
    original = n
    out = []
    p = 2
    while p * p <= n:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            out.append((p, k))
        p += 1
    if n > 1:
        out.append((n, 1))
    assert prod(p**k for p, k in out) == original
    return tuple(out)


def valuation(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def ratio(primes):
    return prod((Fraction(p + 1, p) for p in primes), start=Fraction(1))


def full_forest(a, e):
    """Fully factor both sources; never infer exhaustion from a root sample."""
    assert a >= 1 and e >= 1
    sources = (2**a + 1, 5**e + 1)
    occurrences = defaultdict(list)
    queue = deque()
    for label, source in zip(("A", "B"), sources):
        for q, k in factor(source):
            if q not in (2, 5):
                occurrences[q].extend([(label, None)] * k)
                queue.append(q)
    support = set()
    while queue:
        p = queue.popleft()
        if p in support:
            continue
        support.add(p)
        for q, k in factor(p + 1):
            if q not in (2, 5):
                assert q < p
                occurrences[q].extend([("parent", p)] * k)
                queue.append(q)
    unique = all(len(occurrences[p]) == 1 for p in support)
    integer_balance = (
        sources[0] * sources[1] * prod(p + 1 for p in support)
        == 2 ** (a + 1) * 5**e * prod(support)
    )
    c = valuation(sources[0], 5)
    s = sum(valuation(p + 1, 2) for p in support)
    t = sum(valuation(p + 1, 5) for p in support)
    assert integer_balance == (unique and s == a and c + t == e)
    if not unique:
        return {"unique": False, "balance": False}

    labels = {}
    for p in sorted(support, reverse=True):
        label, parent = occurrences[p][0]
        labels[p] = labels[parent] if label == "parent" else label
    sides = {label: tuple(sorted(p for p in support if labels[p] == label))
             for label in ("A", "B")}
    costs = {
        label: (sum(valuation(p + 1, 2) for p in sides[label]),
                sum(valuation(p + 1, 5) for p in sides[label]))
        for label in ("A", "B")
    }
    roots = {
        label: tuple(sorted(p for p in support if occurrences[p][0][0] == label))
        for label in ("A", "B")
    }
    assert prod(roots["A"]) == sources[0] // 5**c
    assert prod(roots["B"]) == sources[1] // 2
    for label in ("A", "B"):
        ss, tt = costs[label]
        assert ratio(sides[label]) == Fraction(2**ss * 5**tt, prod(roots[label]))
    return {"unique": True, "balance": integer_balance, "c": c,
            "sides": sides, "costs": costs, "roots": roots}


def rational_height_check(components):
    """Check the exact inequalities used in the general height proof."""
    q = sorted(components)
    k = len(q)
    assert k >= 1 and min(q) >= 2
    target = ratio(q)
    assert 1 < target < 2
    V = target.denominator
    T = 2 * k * V
    prefix = Fraction(1)
    denominator_product = 1
    for i, x in enumerate(q):
        assert Fraction(1, V * denominator_product) <= target - prefix
        # Exact telescoping: remaining increment < 2(k-i)/x.
        assert target - prefix < Fraction(2 * (k - i), x)
        assert x < T * denominator_product
        assert x < T ** (2**i)
        prefix *= Fraction(x + 1, x)
        denominator_product *= x
        assert denominator_product < T ** (2 ** (i + 1) - 1)
    assert prefix == target
    assert max(q) < T ** (2 ** (k - 1))


def transfer_check(a, e, forest):
    assert forest["unique"] and forest["balance"]
    sA, tA = forest["costs"]["A"]
    b, tB = forest["costs"]["B"]
    c = forest["c"]
    d = c + tA
    assert a == sA + b and e == d + tB
    FA, FB = ratio(forest["sides"]["A"]), ratio(forest["sides"]["B"])
    assert FA == Fraction(5**d, 2**b) / (1 + Fraction(1, 2**a))
    assert FB == Fraction(2 ** (b + 1), 5**d) / (1 + Fraction(1, 5**e))
    assert 2**b < 5**d < 2 ** (b + 1)
    assert d >= 1 and b >= 2 and b == (5**d).bit_length() - 1
    components = (5**e,) + forest["sides"]["B"]
    k = len(components)
    assert k <= b + 1
    assert ratio(components) == Fraction(2 ** (b + 1), 5**d)
    rational_height_check(components)
    assert e < (d + k) * 2 ** (k - 1)
    assert e < (d + b + 1) * 2**b
    assert e < 4 * d * 2 ** (3 * d - 1)
    if e % 2:
        assert 3 in forest["sides"]["B"]
        assert k <= b
        assert Fraction(5**d, 2**b) < Fraction(3, 2)
        assert e < (d + b) * 2 ** (b - 1)
    return {"a": a, "e": e, "b": b, "d": d,
            "s_A": sA, "t_A": tA, "t_B": tB,
            "P_A": forest["sides"]["A"], "P_B": forest["sides"]["B"]}


def mock_check():
    """The previous common-exponent mock violates the transfer band.

    Its enormous sources are deliberately NOT constructed or called fully
    factored; only exact modular source-root eligibility is checked here.
    """
    P = (3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313,
         397, 487, 499, 823, 997, 1249, 1279, 1459, 1993, 1999, 2503,
         2539, 9739, 12799, 15991, 19477, 20479, 24979, 31981, 38953,
         49957, 51199, 63949, 72949, 102397, 125149, 126949, 255847,
         317599, 409579, 635197, 639949, 819157)
    a = 3149241772646884164364116498962973363834
    e = 5841817
    assert all(factor(p) == ((p, 1),) for p in P)
    parent = {}
    for p in P:
        for q, mult in factor(p + 1):
            if q in (2, 5):
                continue
            assert mult == 1 and q in P and q < p and q not in parent
            parent[q] = p
    roots = tuple(p for p in P if p not in parent)
    assert len(roots) == 14
    labels = {}
    for p in reversed(P):
        if p in parent:
            labels[p] = labels[parent[p]]
        else:
            source2 = pow(2, a, p) == p - 1
            source5 = pow(5, e, p) == p - 1
            assert source2 != source5
            labels[p] = "A" if source2 else "B"
    # This establishes c=1 without ever constructing the enormous 2**a.
    assert pow(2, a, 5) == 4 and pow(2, a, 25) != 24
    c = 1
    PA = tuple(p for p in P if labels[p] == "A")
    PB = tuple(p for p in P if labels[p] == "B")
    sA = sum(valuation(p + 1, 2) for p in PA)
    tA = sum(valuation(p + 1, 5) for p in PA)
    b = sum(valuation(p + 1, 2) for p in PB)
    tB = sum(valuation(p + 1, 5) for p in PB)
    d = c + tA
    assert (len(PA), len(PB), sA, tA, b, tB, d) == (38, 9, 104, 34, 23, 3, 35)
    assert 5**d > 2 ** (b + 1)
    assert sA + b != a and d + tB != e
    # Explicitly retain the source-exhaustion / uniqueness failures.
    assert 277 not in P and (pow(2, a, 277) == 276 or pow(5, e, 277) == 276)
    assert 13 in parent and pow(2, a, 13) == 12
    print("COMMON_EXPONENT_MOCK_TRANSFER_BAND_REJECTED", {"b": b, "d": d})


def small_transfer_corollary_check():
    # For v2(e)=0,1,2, these exact source descendant trees are forced.
    trees = ((1, (3,)), (2, (13, 7)), (4, (313, 157, 79)))
    for seed, tree in trees:
        roots = tuple(p for p, k in factor(5**seed + 1) if p != 2)
        assert len(roots) == 1 and roots[0] == tree[0]
        assert sum(valuation(p + 1, 2) for p in tree) == 2 * (seed.bit_length())
    survivors = []
    for d in (1, 2, 3):
        b = (5**d).bit_length() - 1
        for seed, tree in trees:
            cost = sum(valuation(p + 1, 2) for p in tree)
            # r < 2 / F(tree) and b >= cost are universal necessary conditions.
            if b >= cost and Fraction(5**d, 2**b) < 2 / ratio(tree):
                assert b == cost
                assert prod(p for p, k in factor(5**seed + 1) if p != 2) == tree[0]
                survivors.append((d, b, seed))
    assert survivors == [(1, 2, 1), (2, 4, 2), (3, 6, 4)]
    print("SMALL_TRANSFER_FORCED_SOURCE_TREES", survivors)


def main():
    controls = []
    unique_forests = 0
    for a in range(1, 21):
        for e in range(1, 9):
            forest = full_forest(a, e)
            unique_forests += int(forest["unique"])
            if forest["balance"]:
                controls.append(transfer_check(a, e, forest))
    assert [(x["a"], x["e"], x["b"], x["d"]) for x in controls] == [
        (2, 1, 2, 1), (6, 1, 2, 1), (18, 4, 6, 3)]
    print("FULL_SOURCE_FOREST_PAIRS_CHECKED", 160, "UNIQUE", unique_forests)
    print("KNOWN_CONTROLS_TRANSFER_DATA", controls)
    height_cases = 0
    for k in range(1, 5):
        for q in combinations_with_replacement(range(2, 13), k):
            if ratio(q) < 2:
                rational_height_check(q)
                height_cases += 1
    print("RATIONAL_HEIGHT_EXACT_REGRESSION_CASES", height_cases)
    mock_check()
    small_transfer_corollary_check()
    print("CROSS_SOURCE_TRANSFER_AND_HEIGHT_REGRESSIONS_ACCEPTED")
    print("GENERAL_THEOREMS_ARE_PROVED_IN_THE_ACCOMPANYING_NOTE")
    print("ORIGINAL_H2_UNIFORM_A_UPPER_BOUND_UNPROVED")


if __name__ == "__main__":
    main()
