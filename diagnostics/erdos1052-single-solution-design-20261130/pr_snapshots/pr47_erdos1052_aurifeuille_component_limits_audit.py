#!/usr/bin/env python3
"""Exact audits for the two Aurifeuille source groups when a=2s, s odd.

Standard library only.  Complete local source closures are finite controls,
not asserted full solutions.  The proof of the asymptotic statements is in
the accompanying note; finite enumeration is not a proof of prime infinitude.

Main new finite lemma: if the minus source group has zero total five supply,
its dyadic budget would force a maximal Cunningham chain from 2^h-1.
A modulo-11 or cyclotomic factor then certifies a composite term.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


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


def v_p(n, p):
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


def two_power(n):
    return Fraction(2**n) if n >= 0 else Fraction(1, 2**(-n))


def source_blocks(s):
    assert s >= 3 and s % 2
    h = (s + 1) // 2
    minus = 2**s + 1 - 2**h
    plus = 2**s + 1 + 2**h
    assert minus * plus == 2**(2*s) + 1
    assert gcd(minus, plus) == 1
    assert 2**(s-1) < minus < 2**s < plus < 2**(s+1)
    z = Fraction(1, 2**s)
    eps = Fraction(1, 2**((s-1)//2))
    assert Fraction(minus, 2**s) == 1 - eps + z
    assert Fraction(plus, 2**s) == 1 + eps + z
    assert (minus % 5 == 0) == (s % 8 in (3, 5))
    assert (plus % 5 == 0) == (s % 8 in (1, 7))
    assert v_p(minus, 5) + v_p(plus, 5) == 1 + v_p(s, 5)
    return minus, plus


def complete_two_groups(s):
    blocks = source_blocks(s)
    nodes = {}
    groups = []
    roots_all = []
    for block in blocks:
        fac = factor(block)
        tau = fac.pop(5, 0)
        if any(v != 1 for v in fac.values()):
            raise ValueError("ordinary square in source")
        roots_all.extend(fac)
        groups.append({"roots": tuple(sorted(fac)), "tau": tau, "nodes": set()})
    root_set = set(roots_all)
    suppliers = {}
    for i, group in enumerate(groups):
        todo = list(group["roots"])
        while todo:
            p = todo.pop()
            if p in nodes:
                raise ValueError("ordinary collision")
            assert is_prime(p) and p not in (2, 5)
            fac = factor(p + 1)
            u, v = fac.pop(2), fac.pop(5, 0)
            if any(e != 1 for e in fac.values()):
                raise ValueError("ordinary square in successor")
            children = tuple(sorted(fac))
            nodes[p] = (u, v, children)
            group["nodes"].add(p)
            for child in children:
                if child in suppliers or child in root_set:
                    raise ValueError("ordinary supply collision")
                suppliers[child] = p
                todo.append(child)
    for block, group in zip(blocks, groups):
        vertices = group["nodes"]
        U = sum(nodes[p][0] for p in vertices)
        V = sum(nodes[p][1] for p in vertices)
        K = V + group["tau"]
        F = prod((Fraction(p+1, p) for p in vertices), start=Fraction(1))
        C = two_power(U-s) * 5**K
        assert F == Fraction(2**U * 5**K, block)
        assert F == C / Fraction(block, 2**s)
        group.update(U=U, V=V, K=K, F=F, C=C,
                     leaves=sum(not nodes[p][2] for p in vertices))
    U_total = sum(g["U"] for g in groups)
    k = sum(g["K"] for g in groups)
    m = 2*s-U_total
    C2 = two_power(-m)*5**k
    assert prod((g["C"] for g in groups), start=Fraction(1)) == C2
    return groups, m, k, C2


def maximal_chain_composite(h):
    assert h >= 3
    z = lambda i: 2**i * (2**h-2)+1
    if h < 11:
        for i in range(h):
            if not is_prime(z(i)):
                fac = factor(z(i))
                d = min(fac)
                assert 1 < d < z(i) and z(i) % d == 0
                return i, d, "small exact factor"
        raise AssertionError("missing small obstruction")
    if (h-1) % 10:
        assert len({pow(2, i, 11) for i in range(10)}) == 10
        for i in range(10):
            if z(i) % 11 == 0:
                assert 0 <= i <= h-1 and z(i) > 11
                return i, 11, "modulo 11"
        raise AssertionError("primitive-root obstruction failed")
    x = 2**((h-1)//5)
    i = h-2
    n = z(i)
    d = x*x-x+1
    other = x**8+x**7-x**5-x**4-x**3+x+1
    assert n == x**10-x**5+1 == d*other
    assert 1 < d < n and other > 1
    return i, d, "Phi_6(x) divides Phi_6(x^5)"


def ceil_fraction(x):
    return (x.numerator+x.denominator-1)//x.denominator


def two_sided_gaps(target, maximum_size):
    assert 1 < target < 2 and target.denominator % 2 == 0
    gaps = [target-1]
    cutoffs = [None]
    for n in range(1, maximum_size+1):
        M = ceil_fraction(4/gaps[-1])
        eta = min(gaps[-1]/2, Fraction(1, target.denominator*M**n))
        cutoffs.append(M)
        gaps.append(eta)
    return cutoffs, gaps


def normalized_five_budget(k):
    power = 5**k
    m = power.bit_length()-1
    return m, Fraction(power, 2**m)


def budget_split_audit():
    data = {k: normalized_five_budget(k) for k in range(1, 161)}
    excluded = []
    thresholds = []
    for k, (m, C) in data.items():
        compatible = [j for j in range(1, k)
                      if data[j][0]+data[k-j][0] == m]
        by_record = [j for j in range(1, k) if data[j][1] < C]
        assert compatible == by_record
        for j in range(1, k):
            assert data[j][1]*data[k-j][1]/C in (1, 2)
            assert data[j][1] != C
        if not compatible:
            excluded.append(k)
            h = 0
            while 2**h < 5**k+2:
                h += 1
            thresholds.append(max(23, 2*h-1))
    assert excluded == [1,4,7,10,13,16,19,22,25,28,87,146]
    assert thresholds == [23,23,33,47,61,75,89,103,117,131,405,679]
    print("No positive budget split, k<=160:", excluded)
    print("Corresponding forbidden odd-s thresholds:", thresholds)
    print("Every tested split equals the exact no-binary-carry condition.")


def main():
    print("ERDOS1052: exact Aurifeuille source-group audit")
    for s in range(3, 102, 2):
        source_blocks(s)
    print("Source identity, coprimality, 5-adic split: 50 odd exponents verified.")

    print("\nComplete finite source controls:")
    print("s | group(root count, leaf count, U, K, normalized C) | m | k | C2")
    accepted, rejected = 0, 0
    for s in range(3, 26, 2):
        try:
            groups, m, k, C2 = complete_two_groups(s)
        except ValueError:
            rejected += 1
            continue
        accepted += 1
        print(s, [(len(g["roots"]), g["leaves"], g["U"], g["K"], g["C"])
                  for g in groups], m, k, C2, sep=" | ")
        for g in groups:
            if 1 < g["F"] < 2:
                assert -3*k <= g["U"]-s <= 1
    assert accepted > 0 and rejected > 0
    print("Complete source closures accepted:", accepted,
          "; ordinary square/collision rejected:", rejected)
    print("These controls do not assert that a compatible five source exists.")

    print("\nMaximal Mersenne-start Cunningham chain obstruction:")
    counts = {}
    for h in range(3, 251):
        i, d, reason = maximal_chain_composite(h)
        counts[reason] = counts.get(reason, 0)+1
        assert i <= h-1
    print("All h=3..250 certified:", counts)
    for h in [3, 5, 7, 11, 31, 61]:
        i, d, reason = maximal_chain_composite(h)
        print("h=", h, ", composite index=", i, ", proper factor=", d,
              ", reason=", reason, sep="")

    # Algebra used to force the maximal chain when K_minus=0.
    for h in range(3, 101):
        s = 2*h-1
        A = 2**s-2**h+1
        assert A-(2**(h-1)-1)*(2**h-1) == 2**(h-1)
        assert A > (2**(h-1)-1)*(2**h-1)
        assert v_p(A-1, 2) == h
        assert 2**(h-1)*(2**h-2)+1 == A
        assert 2*h > s
    print("Leaf lower bound, one-leaf budget, terminal-run equality: verified.")

    checked = 0
    for k in range(7):
        for s in range(3, 62, 2):
            h = (s+1)//2
            minus, plus = source_blocks(s)
            for K in range(k+1):
                for U in range(s+3):
                    numerator = 2**U*5**K
                    Fminus = Fraction(numerator, minus)
                    Cminus = Fraction(numerator, 2**s)
                    if 2**h >= 5**k+2 and Fminus >= 1:
                        assert Cminus >= 1
                    if Cminus == 1:
                        assert U == s and K == 0
                    Fplus = Fraction(numerator, plus)
                    Cplus = Fraction(numerator, 2**s)
                    if Fplus >= 1:
                        assert Cplus > 1
                    checked += 1
    print("Explicit normalized-minus positivity controls:", checked)

    print("\nExact positive split of the five budget:")
    budget_split_audit()

    print("\nTwo-sided bounded-cardinality gaps:")
    target = Fraction(5, 4)
    cutoffs, gaps = two_sided_gaps(target, 3)
    assert gaps == [Fraction(1,4), Fraction(1,64),
                    Fraction(1,262144), Fraction(1,2**62)]
    primes = [p for p in range(3, 80) if p != 5 and is_prime(p)]
    checks = 0
    for n in range(4):
        for size in range(n+1):
            for subset in combinations(primes, size):
                F = prod((Fraction(p+1,p) for p in subset), start=Fraction(1))
                if F < 2:
                    assert F != target
                    assert abs(F-target) >= gaps[n]
                    checks += 1
    print("Finite sets checked on both sides:", checks)
    print("N | eta_N | odd s at/above which <=N vertices is impossible")
    for n, eta in enumerate(gaps):
        r = 0
        while 2**r < 4/eta:
            r += 1
        s0 = 2*r+1
        assert 4*Fraction(1,2**r) <= eta
        print(n, eta, s0, sep=" | ")
    assert [2*((4/eta).numerator.bit_length()-1)+1 for eta in gaps] == [9,17,41,129]
    for s in range(3, 102, 2):
        minus, plus = source_blocks(s)
        eps = Fraction(1,2**((s-1)//2))
        for C in [Fraction(5,4), Fraction(25,16), Fraction(125,64)]:
            for A in [minus, plus]:
                F = C/Fraction(A,2**s)
                assert 0 < abs(F-C) < 4*eps
    print("Exponential source-group approximation: 300 exact controls passed.")
    print("PASS: all exact source-group and composite certificates verified.")
    print("The general fixed-e bound and arbitrary multiple-chain rationality remain unproved.")


if __name__ == "__main__":
    main()

