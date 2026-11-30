#!/usr/bin/env python3
"""Exact audits for limit-component structure and two-tail restrictions.

No infinite prime family is asserted. Periodic integer chains below are
algebraic controls; their primality or disjointness fails as explicitly shown.
"""
from fractions import Fraction
from math import isqrt, prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def scc(graph):
    index, low, stack, active, result = {}, {}, [], set(), []

    def visit(v):
        index[v] = low[v] = len(index)
        stack.append(v)
        active.add(v)
        for w, _ in graph[v]:
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in active:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            block = []
            while True:
                w = stack.pop()
                active.remove(w)
                block.append(w)
                if w == v:
                    break
            result.append(set(block))

    for v in graph:
        if v not in index:
            visit(v)
    return result


def graph_for(modulus, exponent_modulus, residue, order):
    exponents = [u for u in range(order) if u % exponent_modulus == residue]
    return {
        x: [(y, u) for u in exponents
            if (y := (pow(2, u, modulus) * x - 1) % modulus)
            not in (0, modulus - 1)]
        for x in range(1, modulus - 1)
    }


def recurring_blocks(graph):
    return [b for b in scc(graph)
            if len(b) > 1 or any(y == next(iter(b))
                                for y, _ in graph[next(iter(b))])]


def periodic_delta(word):
    total = sum(word)
    prefix = 0
    numerator = 0
    for u in word:
        prefix += u
        numerator += 2 ** (total - prefix)
    return Fraction(numerator, 2**total - 1)


def prefixes(base, word, steps):
    result = [(base, 0, Fraction(0))]
    q, exponent, partial = base, 0, Fraction(0)
    for n in range(steps):
        u = word[n % len(word)]
        q = 2**u * q - 1
        exponent += u
        partial += Fraction(1, 2**exponent)
        assert Fraction(q, 2**exponent) == base - partial
        result.append((q, exponent, partial))
    return result


def main():
    print("LIMIT COMPONENTS: exact congruence and rational-gap audit")

    graph5 = graph_for(5, 2, 1, 4)
    assert graph5 == {1: [(1, 1), (2, 3)], 2: [(3, 1)], 3: [(3, 3)]}
    recurrent5 = recurring_blocks(graph5)
    assert {frozenset(b) for b in recurrent5} == {frozenset({1}), frozenset({3})}
    print("mod5 transitions:", graph5)
    print("Every infinite admissible path eventually stays at1 or3.")
    print("Tail types: q=1mod30,u=1mod4; or q=13mod30,u=3mod4.")

    for residue, cycle in [
        (1, [(2, 1, 3), (3, 5, 10), (10, 1, 2)]),
        (3, [(1, 3, 7), (7, 3, 4), (4, 7, 1)]),
    ]:
        graph17 = graph_for(17, 4, residue, 8)
        recurring = recurring_blocks(graph17)
        assert sorted(map(len, recurring)) == [1, 13]
        for x, u, y in cycle:
            assert (y, u) in graph17[x]
        assert len({u for _, u, _ in cycle}) == 2
        print("mod17 type", residue, "recurrent SCC sizes:", sorted(map(len, recurring)))
        print("Mixed-exponent residue cycle:", cycle)
    print("These finite residue cycles do not assert infinite prime chains.")

    controls = [(31, [1, 5], 1), (13, [3, 3], 3), (7, [1, 3], None)]
    for base, exponents, typ in controls:
        q = base
        values = [q]
        assert is_prime(q)
        for u in exponents:
            q = 2**u * q - 1
            assert is_prime(q) and q % 3 == 1
            if typ is not None:
                assert u % 4 == typ
                assert q % 30 == {1: 1, 3: 13}[typ]
            values.append(q)
        print("Certified finite prime prefix:", values, "exponents:", exponents)

    # Periodic integer controls satisfying the two locked residue types.
    # The infinite sequences have composites; they are not prime-chain models.
    base1, word1, typ1 = 31, [1, 5], 1
    base2, word2, typ2 = 13, [3, 7], 3
    delta1, delta2 = periodic_delta(word1), periodic_delta(word2)
    alpha1, alpha2 = base1 - delta1, base2 - delta2
    target = alpha1 * alpha2
    beta1, beta2 = Fraction(2, 1), Fraction(8, 7)
    assert delta1 < 1 and delta2 < Fraction(1, 7)
    assert alpha1 == Fraction(640, 21)
    assert alpha2 == Fraction(4390, 341)
    ps, zs = prefixes(base1, word1, 7), prefixes(base2, word2, 7)
    count = 0
    for n, (p, s, partial1) in enumerate(ps):
        for m, (z, t, partial2) in enumerate(zs):
            theta = 2**s * (delta1 - partial1)
            phi = 2**t * (delta2 - partial2)
            u, v = word1[n % len(word1)], word2[m % len(word2)]
            assert 0 < theta < beta1 / 2**u
            assert 0 < phi < beta2 / 2**v
            assert p % 30 == 1 and z % 30 == 13
            gap = p * z - target * 2**(s + t)
            assert gap == p * phi + z * theta - theta * phi > 0
            D, A = target.denominator, target.numerator
            integer_gap = D * p * z - A * 2**(s + t)
            assert integer_gap == D * gap
            assert integer_gap.denominator == 1
            assert integer_gap % 2 == 1
            assert gap >= Fraction(1, D)
            upper = beta2 * p / 2**v + beta1 * z / 2**u
            assert gap < upper
            kappa = (D * 13 - A * 2**(s + t)) % 30
            assert kappa in range(1, 30, 2)
            assert integer_gap >= kappa
            assert upper > Fraction(kappa, D)
            count += 1
    assert not is_prime(ps[3][0]) or not is_prime(zs[3][0])
    print("Locked-type periodic integer controls:", count, "exact prefix-pair identities.")
    print("Their target is", target, "; not a source-compatible pure-power numerator target.")
    print("At least one initial tested term is composite, so these are algebra controls.")

    # Structured target with odd exponents alone. It fails both relevant
    # prime-chain requirements: the chains overlap, and later terms composite.
    xword, yword = [1, 3], [3, 1]
    xdelta, ydelta = periodic_delta(xword), periodic_delta(yword)
    assert xdelta == Fraction(3, 5) and ydelta == Fraction(1, 5)
    structured_target = (7 - xdelta) * (13 - ydelta)
    assert structured_target == Fraction(2**11, 25)
    xs, ys = prefixes(7, xword, 7), prefixes(13, yword, 7)
    assert xs[1][0] == ys[0][0] == 13
    assert xs[3][0] == ys[2][0] == 205 and not is_prime(205)
    structured_count = 0
    for p, s, d1 in xs:
        for z, t, d2 in ys:
            theta, phi = 2**s * (xdelta - d1), 2**t * (ydelta - d2)
            E = 25 * p * z - 2**(11 + s + t)
            assert E > 0 and E % 2 == 1
            assert Fraction(E, 25) == p * phi + z * theta - theta * phi
            residue3 = (25 - (-1)**(11 + s + t)) % 3
            least_odd3 = {0: 3, 1: 1, 2: 5}[residue3]
            assert E % 3 == residue3 and E >= least_odd3
            structured_count += 1
    print("Structured target2^11/25:", structured_count, "exact gap identities.")
    print("Odd exponents hold, but shared13 and composite205 exclude prime-chain use.")

    # Every possible stable residue phase for the actual 2^M/H target.
    crt_count = 0
    for H in range(1, 102, 2):
        for M in range(1, 9):
            for S in range(9):
                for a in [1, 13]:
                    for b in [1, 13]:
                        kappa = (H * a * b - 2**(M + S)) % 30
                        assert kappa in range(1, 30, 2)
                        for p in [a + 30, a + 90]:
                            for z in [b + 30, b + 90]:
                                E = H * p * z - 2**(M + S)
                                assert E % 30 == kappa
                                if E > 0:
                                    assert E >= kappa
                        crt_count += 1
    print("Structured mod30 phase checks:", crt_count)
    print("PASS: all component-tail congruence and exact-gap controls verified.")
    print("No multiple-prime-chain irrationality theorem or complete H2 proof asserted.")


if __name__ == "__main__":
    main()

