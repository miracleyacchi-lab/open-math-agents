#!/usr/bin/env python3
"""Exact, reproducible certificate: in the one-repeated-odd-prime-five
unitary-perfect balance with a>=1, e>=2, the prime 3 must occur in P.

Conditional on the original exact balance and the already accepted
squarefree-odd-prime successor lemmas. This checks the finite B=128
prefix and rational infinite-tail inequalities. No finite upper bound
on a is asserted; no Lean kernel check of this new theorem is claimed.
"""
from fractions import Fraction
from math import isqrt, prod

B = 128
EXPECTED = (7, 13, 19, 31, 37, 61, 73, 79, 103, 127)

def isprime(n):
    if n < 2: return False
    return all(n % d for d in range(2, isqrt(n) + 1))

def factors(n):
    if n < 1: raise ValueError(n)
    original=n;result=[];d=2
    while d*d<=n:
        if n%d:
            d+=1;continue
        k=0
        while n%d==0:
            k+=1;n//=d
        result.append((d,k));d+=1
    if n>1:result.append((n,1))
    assert prod(p**k for p,k in result)==original
    assert all(isprime(p) for p,k in result)
    return result

def eligible_recursive(p):
    """Independent naive DFS of an *individual* support descendant tree."""
    seen=set()
    def dfs(q):
        if q in seen: return False
        if not isprime(q) or q==5 or q%3!=1: return False
        seen.add(q)
        for r,k in factors(q+1):
            if r in (2,5): continue
            if k!=1 or not dfs(r): return False
        return True
    return dfs(p)

def eligible_dynamic():
    """A second implementation, bottom-up with disjoint cached subtrees."""
    descendants={}
    for p in range(7,B+1,2):
        if not isprime(p) or p%3!=1: continue
        candidate={p};ok=True
        for q,k in factors(p+1):
            if q in (2,5): continue
            if k!=1 or q not in descendants or candidate.intersection(descendants[q]):
                ok=False;break
            candidate.update(descendants[q])
        if ok: descendants[p]=frozenset(candidate)
    return tuple(descendants)

def geometric_smooth_large_leaves():
    """For primes l>B without odd successors and 3 not supported,
    l+1=2^k*5^t, k>=1,t>=0, and k+t is odd (l mod 3 = 1).
    Reciprocals of l and its unique upward ancestor chain are
    bounded by 4/(2^k*5^t). Exact geometric terms for B=128:
      t=0,k odd>=9: 1/96
      t=1,k even>=6: 1/60
      t=2,k odd>=3: 2/75
      t=3,k even>=2: 4/375
      t>=4: 11/2250.
    """
    terms = (Fraction(1,96), Fraction(1,60),
             Fraction(2,75), Fraction(4,375), Fraction(11,2250))
    result=sum(terms,Fraction())
    assert result==Fraction(499,7200)
    # Independently rebuild finite t=0..3 via parity-filtered k-geometric sum.
    direct=Fraction(0)
    for t in range(4):
        power=5**t
        k=max(1,(B//power).bit_length())
        if (k+t)%2!=1:k+=1
        direct+=Fraction(16,3*(2**k)*power)
    assert direct+Fraction(11,2250)==result
    return result

def ratio(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

def main():
    dynamic=eligible_dynamic()
    independent=tuple(p for p in range(7,B+1,2) if eligible_recursive(p))
    assert dynamic==independent==EXPECTED, (dynamic,independent)
    for p in dynamic:
        assert isprime(p) and p%3==1
    small_product=prod(Fraction(p+1,p) for p in dynamic)
    assert small_product==Fraction(6710886400,4601725747)

    # No shared odd-prime successor implies at most one parent per q,
    # and each ancestor rises at least geometrically in p-1.
    # Every actual small supported prime is among EXPECTED.
    boundary_reciprocals=Fraction(2*len(EXPECTED),B)
    assert boundary_reciprocals==Fraction(5,32)
    leaves=geometric_smooth_large_leaves()
    total_tail_reciprocals=boundary_reciprocals+leaves
    assert total_tail_reciprocals==Fraction(203,900)
    # Elementary inequality: ∏(1+u_i)≤1/(1−Σu_i), 0≤Σu_i<1.
    full_product_upper=small_product/(1-total_tail_reciprocals)
    assert full_product_upper==Fraction(6039797760000,3207402845659)

    # If 3 not in P, then a,e even (otherwise 3 divides a source).
    # a=2: exact two-adic budget says |P|≤2. All p in P are
    # 1 mod 3, so p>=7; the two smallest primes are 7 and 13.
    a2_possible_upper=Fraction(8,7)*Fraction(14,13)
    assert a2_possible_upper==Fraction(16,13)
    assert ratio(2,2)==Fraction(20,13)>a2_possible_upper
    # a=4: 17 divides 2^4+1 and 17 mod 3=2; closure forces
    # 3 into P, contradiction to 3 absent.
    assert 2**4+1==17 and isprime(17) and 17%3==2
    assert (17+1)%3==0
    # For all even a>=6 and even e>=2, the required product is
    # at least its a=6,e=2 value, strictly above the global upper.
    assert ratio(6,2)==Fraction(320,169)
    assert full_product_upper<ratio(6,2)
    assert full_product_upper<Fraction(19,10)

    print("THREE_FREE_PREFIX_ELIGIBLE_PRIMES",dynamic)
    print("THREE_FREE_PREFIX_EXACT_PRODUCT_UPPER",small_product)
    print("THREE_FREE_INFINITE_LEAF_RECIPROCAL_UPPER",leaves)
    print("THREE_FREE_FULL_TAIL_RECIPROCAL_UPPER",total_tail_reciprocals)
    print("THREE_FREE_GLOBAL_SUPPORT_PRODUCT_UPPER",full_product_upper)
    print("MINIMUM_REQUIRED_PRODUCT_IF_A_E_EVEN_AND_A_GE6",ratio(6,2))
    print("A_2_AND_A_4_EXCLUDED_WITHOUT_FINITE_SEARCH")
    print("ERDOS1052_THREE_MUST_DIVIDE_SOLE_REPEATED_FIVE_UNITARY_PERFECT_CERTIFICATE_ACCEPTED")
    print("NOT_A_PROOF_OF_H2_UNIFORM_A_UPPER_BOUND")

if __name__=="__main__":
    main()
