#!/usr/bin/env python3
"""Exact arithmetic certificate for the unbounded-prime leaf exclusions.
The algebraic argument eliminating the remaining four-leaf branch is in the note.
No numerical optimizer or third-party package is used.
"""
from fractions import Fraction as Q
from math import isqrt, prod


def spf_table(n):
    s = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if s[p] == p:
            for k in range(p*p, n+1, p):
                if s[k] == k:
                    s[k] = p
    return s


def factors(n, s):
    ans = {}
    while n > 1:
        p = s[n]
        ans[p] = ans.get(p, 0) + 1
        n //= p
    return ans


def required(a, e):
    return Q(2**(a+1), 2**a+1) * Q(5**e, 5**e+1)


def small_a():
    s = spf_table(2**13+2)
    counts = {}
    for k, q in ((1, 3), (2, 13), (4, 313)):
        assert s[q] == q and pow(5, k, q) == q-1
    for a in range(1, 14):
        sf = factors(2**a+1, s)
        for q0 in (3, 13, 313):
            if any(v > 1 for q, v in sf.items() if q != 5) or q0 in sf:
                why = 'source collision'
            else:
                P = {q for q in sf if q != 5} | {q0}
                todo = list(P)
                why = None
                while todo and why is None:
                    p = todo.pop()
                    for q, v in factors(p+1, s).items():
                        if q in (2, 5):
                            continue
                        if v != 1 or q in P:
                            why = 'successor collision'
                            break
                        P.add(q)
                        todo.append(q)
                if why is None:
                    w = sum(factors(p+1, s).get(2, 0) for p in P)
                    if w > a:
                        why = '2-budget exceeded'
                    elif w == a and sf.get(5, 0) + sum(factors(p+1, s).get(5, 0) for p in P) < 41:
                        why = 'exact 5-budget below 41'
            assert why is not None, (a, q0)
            counts[why] = counts.get(why, 0) + 1
    assert sum(counts.values()) == 39
    print('SMALL_A_39_CASES', counts, flush=True)


def graph(B, s, b=None, sources=()):
    # Every ordinary prime except the possible unique b is 3 or 1 mod 3.
    # Ordinary successors must be squarefree, already admitted, disjoint,
    # and a declared source may never occur as a proper descendant.
    sources = set(sources)
    C, ch, vals, paths = {}, {}, {}, {}
    for p in range(3, B+1, 2):
        if p == 5 or s[p] != p or (p != 3 and p != b and p % 3 != 1):
            continue
        children = {q: v for q, v in factors(p+1, s).items() if q not in (2, 5)}
        S = {p}
        for q, v in children.items():
            if v != 1 or q not in C or not S.isdisjoint(C[q]):
                break
            S.update(C[q])
        else:
            if not (S-{p}).isdisjoint(sources):
                continue
            C[p] = frozenset(S)
            ch[p] = tuple(sorted(children))
            f = Q(p+1, p)
            vals[p] = f * prod(vals[q] for q in children)
            paths[p] = {p: f} if not children else {l: f*v for q in children for l, v in paths[q].items()}
    assert all(set(ch[p]) <= C.keys() for p in C)
    return C, ch, vals, paths


def path_upper(B, data, L, forced=()):
    C, ch, vals, paths = data
    best = {}
    for d in paths.values():
        for l, f in d.items():
            best[l] = max(best.get(l, Q(0)), f)
    fixed = set().union(*(paths[p].keys() for p in forced))
    assert len(fixed) <= L
    free = sorted((l for l in best if l not in fixed), key=lambda l: best[l], reverse=True)[:L-len(fixed)]
    selected = sorted(fixed) + free
    # At most L leaf-to-root paths cover all vertices. Shared vertices only
    # increase this upper bound. The infinite tail is at most 2L/B.
    F = prod(best[l] for l in selected) / (1-Q(2*L, B))
    return F, selected


def path_certificates():
    B = 10**6
    s = spf_table(B+1)
    R = required(14, 41)
    data = graph(B, s, sources=(3,))
    U = {}
    for L in range(3, 10):
        U[L], leaves = path_upper(B, data, L)
        assert U[L] < R
        bcut = 1 + 2*U[L]/(R-U[L])
        cut = bcut.numerator//bcut.denominator + 1
        assert U[L]*Q(cut+1, cut-1) < R
        print('PATH_UPPER', L, 'bound', str(U[L]), 'decimal', float(U[L]), 'b_at_least', cut, 'leaves', leaves, flush=True)
    assert U[9]*(1+Q(1, 2**21+1)) < R
    assert U[4]*Q(48, 46) < R
    data4 = graph(B, s, sources=(3, 313))
    U4, leaves = path_upper(B, data4, 4, forced=(3, 313))
    assert U4*Q(30, 28) < R
    print('E4_SOURCE_PATH_UPPER_4', U4, float(U4), leaves, flush=True)
    print('PATH_CERTIFICATES_ACCEPTED', flush=True)


def prefix_test(B, L, b, sources, forced):
    s = spf_table(B+1)
    C, ch, vals, paths = graph(B, s, b, sources)
    sources = set(sources)
    forced = set(forced)
    assert sources <= C.keys() and forced <= C.keys()
    base = frozenset().union(*(C[p] for p in sources))
    assert sum(len(C[p]) for p in sources) == len(base)
    leaves = {p for p in C if not ch[p]}
    count = {p: len(C[p] & leaves) for p in C}
    baseV = prod(vals[p] for p in sources)
    left = L - len(base & leaves)
    assert left >= 0
    target = required(14, 41) * (1-Q(2*L, B))
    keys = sorted((p for p in C if C[p].isdisjoint(base) and count[p] <= left and baseV*vals[p] < 2), key=lambda p: vals[p], reverse=True)
    visited = 0
    def dfs(i, S, V, rem, roots):
        nonlocal visited
        visited += 1
        if target <= V < 2 and forced <= S:
            return (roots, str(V), sorted(S))
        if rem <= 0:
            return None
        for j in range(i, len(keys)):
            p = keys[j]
            # Every further component uses >=1 leaf; their factors are
            # no greater than the current factor in this descending list.
            if V*vals[p]**rem < target:
                break
            if count[p] > rem or not C[p].isdisjoint(S):
                continue
            V1 = V*vals[p]
            if V1 >= 2:
                continue
            ans = dfs(j+1, S|C[p], V1, rem-count[p], roots+[p])
            if ans is not None:
                return ans
        return None
    ans = dfs(0, base, baseV, left, sorted(sources))
    return len(C), visited, ans


def prefix_certificates():
    cases = [(4, 23, (13,), (3,7,13,23)),
             (4, 29, (13,), (3,7,13,29)),
             (4, 23, (313,), (3,23,313)),
             (6, 47, (13,), (3,7,13,47)),
             (6, 59, (13,), (3,7,13,59))]
    for L, b, src, forced in cases:
        m, visits, witness = prefix_test(100000, L, b, src, forced)
        assert witness is None, (L, b, src, witness)
        print('PREFIX_EXCLUSION', L, b, src, 'eligible', m, 'visited', visits, flush=True)
    print('PREFIX_CERTIFICATES_ACCEPTED', flush=True)


def algebra_regression():
    assert pow(2, 20, 25) == 1
    assert [i for i in range(20) if pow(2, i, 25) == 24] == [10]
    assert (2**10+1) % 41 == 0
    assert 4**9+1 == 5*13*37*109
    # Residue table for the two coprime Sophie-Germain factors.
    for d in range(4):
        z = 2**d
        am, ap = 2*z*z-2*z+1, 2*z*z+2*z+1
        assert am*ap == 4*z**4+1
        if d == 0:
            assert ap % 5 == 0 and am % 3 == 1
        elif d == 1:
            assert am % 5 == 0 and ap % 3 == 1
        elif d == 2:
            assert am % 5 == 0 and ap % 3 == 2
        else:
            assert ap % 5 == 0 and am % 3 == 2
    assert all((z*z+sign*z+1) % 5 for z in range(5) for sign in (-1,1))
    # Minus branch: any nontrivial odd factor of d furnishes an explicit
    # proper divisor at one of the forced chain positions.
    for t in range(2, 8):
        N = 2**(2**t)+1
        j = 2**(t+1)-1
        for k in range(1, 5):
            d = 2**t*3**k
            assert 1 <= j <= d
            assert (pow(2,j,N)*(pow(2,d,N)-1)+1) % N == 0
    # Plus branch: d=3^(2k). This checks modular identities without any
    # primality assumption or computing the enormous power 2^d.
    for k in range(1, 25):
        d = 3**(2*k)
        z = pow(2,d,25)
        assert z in (2,12)
        assert (z*(z+1)+4) % 25 == 10
    # The smallest d in the plus branch is 9.
    z=2**9
    assert (z*(z+1)+4)//20 == 13133 and 13133 > 11 and 13133 % 3 == 2
    print('ALGEBRA_REGRESSION_ACCEPTED', flush=True)


if __name__ == '__main__':
    small_a()
    path_certificates()
    prefix_certificates()
    algebra_regression()
    print('ERDOS1052_FOUR_LEAF_EXCLUSION_CERTIFICATE_ACCEPTED', flush=True)
