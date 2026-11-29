#!/usr/bin/env python3
"""Exact 8+342 case certificate forcing 31 and 37 in the 3-sourced branch.

Uses the prior independently proved global 13/19-forcing theorem.
An infinite-prime tail is bounded in the companion note. This is not
a Lean-kernel proof, and the original H2 upper bound remains open.
"""
from fractions import Fraction
from itertools import product
from math import prod, isqrt

def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))

def factor(n):
    original = n
    out = []
    j = 2
    while j*j <= n:
        if n % j:
            j += 1
            continue
        v = 0
        while n % j == 0:
            n //= j
            v += 1
        out.append((j, v))
        j += 1
    if n > 1:
        out.append((n, 1))
    assert prod(p**v for p, v in out) == original and all(prime(p) for p, v in out)
    return tuple(out)

def admissible_dfs(p, omitted):
    seen = set()
    def visit(q):
        if q in seen or q == omitted or not prime(q) or (q != 3 and q%3 != 1):
            return False
        seen.add(q)
        for r, v in factor(q + 1):
            if r in (2, 5):
                continue
            if v != 1 or not visit(r):
                return False
        return True
    return visit(p)

def geometric_large_leaf_reciprocal_bound(limit):
    # Exact bound over ALL h,t, including unbounded t.
    T = 1
    while 5**T <= limit:
        T += 1
    terms = []
    for t in range(T):
        h = max(1, (limit // 5**t).bit_length())
        if (h+t)%2 != 1:
            h += 1
        terms.append(Fraction(16, 3 * 2**h * 5**t))
    terms.append(Fraction(35 if T%2 else 55, 18 * 5**T))
    return sum(terms,Fraction(0)), tuple(terms)

def required(a,e):
    return Fraction(2**(a+1),2**a+1) * Fraction(5**e,5**e+1)

def disjoint_descendants(limit, excluded):
    D={3:frozenset((3,))}
    for p in range(7,limit+1,2):
        if p==excluded or not prime(p) or p%3!=1: continue
        s={p}
        for q,v in factor(p+1):
            if q in (2,5): continue
            if v!=1 or q not in D or not s.isdisjoint(D[q]):
                break
            s.update(D[q])
        else:
            D[p]=frozenset(s)
    # Independent full trial division DFS on every small odd candidate.
    assert tuple(D)==tuple(
        p for p in range(3,limit+1,2) if admissible_dfs(p,excluded))
    return D

def prove_missing(excluded,limit,forced,parent_constraints,
                  small_upper,beta_upper,expected_size,
                  expected_worst_case,expected_beta):
    D=disjoint_descendants(limit,excluded)
    S=tuple(D)
    assert len(S)==expected_size and set(forced).issubset(D)
    assert 13 in D and 7 in D and (13+1)%7==0
    banned_7={p for p in S if (p+1)%7==0 and p!=13}
    # A q-parent can be external to this cutoff: None includes that case.
    parents={q:tuple(p for p in S if (p+1)%q==0)
             for q in parent_constraints}
    print("NO",excluded,"ELIGIBLE_COUNT",len(S))
    for q in parent_constraints:
        print("NO",excluded,"PARENT_CHOICES",q,parents[q])
    best=Fraction(0); best_case=None; ncases=0
    for choice in product(*((None,)+parents[q] for q in parent_constraints)):
        banned=set(banned_7)
        for q,selected in zip(parent_constraints,choice):
            banned.update(p for p in parents[q] if p!=selected)
        # A selected p forces ALL its ordinary-prime descendants.
        candidates=[p for p in S if D[p].isdisjoint(banned)]
        prefix=prod([Fraction(p+1,p) for p in candidates])
        assert prefix<small_upper,(excluded,choice,prefix)
        if prefix>best:
            best=prefix
            best_case=choice
        ncases+=1
    assert best_case==expected_worst_case
    leaf,blocks=geometric_large_leaf_reciprocal_bound(limit)
    beta=Fraction(2*(len(S)-1),limit)+leaf
    assert beta==expected_beta and beta<beta_upper
    global_bound=small_upper/(1-beta_upper)
    assert best/(1-beta)<global_bound<required(7,6)
    print("NO",excluded,"CASES_CHECKED",ncases)
    print("NO",excluded,"WORST_PARENT_CASE",best_case)
    print("NO",excluded,"WORST_EXACT_PREFIX_PRODUCT",best)
    print("NO",excluded,"LEAF_BLOCKS",blocks)
    print("NO",excluded,"EXACT_ALL_PRIME_TAIL_BETA",beta)
    print("NO",excluded,"SIMPLE_GLOBAL_PRODUCT_LT",global_bound)
    return best,beta

def main():
    assert required(7,6)==Fraction(2000000,1007877)
    prove_missing(
        excluded=31,limit=5000,forced=(3,7,13,19),
        parent_constraints=(19,),
        small_upper=Fraction(48,25),beta_upper=Fraction(3,100),
        expected_size=61,expected_worst_case=(37,),
        expected_beta=Fraction(3187,115200))
    assert Fraction(192,97)<required(7,6)
    prove_missing(
        excluded=37,limit=30000,forced=(3,7,13,19,31),
        parent_constraints=(19,31),
        small_upper=Fraction(1953,1000),beta_upper=Fraction(7,500),
        expected_size=195,expected_worst_case=(151,61),
        expected_beta=Fraction(794933,57600000))
    assert Fraction(1953,986)<required(7,6)
    print("THREE_SOURCED_GLOBAL_31_AND_37_FORCING_EXACT_AUDIT_ACCEPTED")
    print("ORIGINAL_ERDOS1052_H2_REMAINS_OPEN")

if __name__=="__main__":
    main()
