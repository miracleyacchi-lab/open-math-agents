#!/usr/bin/env python3
"""Exact arithmetic regression for Fermat-root and source v5 H2 research.

The mathematical universal statements are proved in the accompanying
.md note. These finite checks are NOT a proof of the original H2.
"""
from math import isqrt, prod

FACTORS={2:(17,),3:(257,),4:(65537,),
         5:(641,6700417),6:(274177,67280421310721)}

def prime_by_trial(n):
    if n<2:return False
    if n%2==0:return n==2
    if n%3==0:return n==3
    j=5
    while j<=isqrt(n):
        if n%j==0 or n%(j+2)==0:return False
        j+=6
    return True

def v(n,p):
    j=0
    while n%p==0:n//=p;j+=1
    return j


def factor_by_trial(n):
    """Exact multiplicity-preserving factorization for small source controls."""
    assert n >= 1
    original = n
    factors = {}
    p = 2
    while p * p <= n:
        if n % p == 0:
            count = 0
            while n % p == 0:
                n //= p
                count += 1
            factors[p] = count
        p += 1 if p == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    assert prod(p**exponent for p, exponent in factors.items()) == original
    assert all(prime_by_trial(p) for p in factors)
    return factors


def audit_even_five_source_signs():
    """Counterexamples to false b|5^e+1, and exact valid source constraints."""
    # The factor 2 ALONE explains 5^e+1=2(mod3); its odd cofactor is 1.
    source_controls = {}
    for e in range(2, 15, 2):
        source = 5**e + 1
        assert source % 12 == 2
        assert v(source, 2) == 1 and v(source, 5) == 0
        odd_part = source // 2
        assert odd_part % 2 == odd_part % 3 == 1
        factors = factor_by_trial(odd_part)
        bad = sum(m for q, m in factors.items() if q % 3 == 2)
        assert bad % 2 == 0
        assert all(q % 4 == 1 for q in factors)
        if bad == 0 and all(m == 1 for m in factors.values()):
            # These are the source tests compatible with the necessary
            # ordinary-prime uniqueness and modulo-3 conditions.
            assert all(q % 12 == 1 for q in factors)
        source_controls[e] = (factors, bad)
    assert source_controls[2] == ({13: 1}, 0)
    assert source_controls[4] == ({313: 1}, 0)
    assert source_controls[8][1] == 2
    assert source_controls[10][1] == 2

    # A genuine even-even unitary-perfect example, not an H2 solution (e=4).
    support = (3, 7, 11, 13, 19, 37, 79, 109, 157, 313)
    a, e, b = 18, 4, 11
    assert 2**a * 5**e * prod(support) == 146361946186458562560000
    assert ((2**a + 1) * (5**e + 1) * prod(q + 1 for q in support)
            == 2**(a + 1) * 5**e * prod(support))
    assert (5**e + 1) % b != 0 and (2**a + 1) % b != 0
    assert [q for q in support if (q + 1) % b == 0] == [109]
    assert set(factor_by_trial((5**e + 1)//2)) == {313}
    for q in (313,):
        assert q % 12 == 1
        assert v(q + 1, 2) == 1 and v(q + 1, 5) % 2 == 0
        assert (q + 1) % b != 0

    # These are only source-pair NEGATIVE CONTROLS, not genuine balances.
    assert 2**4 + 1 == 17 and 5**2 + 1 == 26 and 26 % 17 != 0
    assert 2**10 + 1 == 5**2 * 41 and (5**4 + 1) % 41 != 0

    # q=45289 is a good-mod3 source prime for e=34, but has an odd
    # five-adic successor and the exceptional q+1 factor 647=2(mod3).
    # e=34 is NOT an H2 solution; this is an exact parity example.
    q = 45289
    assert prime_by_trial(q) and pow(5, 34, q) == q - 1
    assert q % 12 == 1 and v(q + 1, 2) == 1 and v(q + 1, 5) == 1
    assert factor_by_trial(q + 1) == {2: 1, 5: 1, 7: 1, 647: 1}
    assert 647 % 3 == 2 and prime_by_trial(647)
    # Genuine all-a exclusion for e=74*odd: source and descendant 3 collision.
    assert all(prime_by_trial(p) for p in (9769, 977, 163, 41))
    assert pow(5, 74, 9769) == 9768
    assert 9769+1 == 2*5*977
    assert 977+1 == 2*3*163
    assert 163+1 == 4*41
    assert 41+1 == 2*3*7
    assert 977 % 3 == 41 % 3 == 2
    forbidden_e_d = {5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}
    assert 74 >= 41 and 74 % 8 != 0
    assert all(74 % (2*d) != d for d in forbidden_e_d)
    print("EVEN_FIVE_SOURCE_E74_ODD_MULTIPLE_COLLISION_ACCEPTED")
    print("EVEN_FIVE_SOURCE_ODD_COFACTOR_AND_ROOT_PARITY_ACCEPTED")
    print("B_NOT_IN_EVEN_FIVE_SOURCE_POSITIVE_CONTROL_ACCEPTED")
    print("FALSE_CROSS_SOURCE_B_SQUARED_ELIMINATION_REJECTED")

def main():
    audit_even_five_source_signs()
    for t,fs in FACTORS.items():
        F=2**(2**t)+1
        assert prod(fs)==F and len(fs)==len(set(fs))
        assert all(prime_by_trial(p) for p in fs)
        assert F%3==2 and F%5==2
        bad=[p for p in fs if p%3==2]
        assert len(bad)==1
        b=bad[0]
        for p in fs:
            assert pow(2,2**t,p)==p-1
            assert pow(2,2**(t+1),p)==1
            # Odd multiplier divisible by p forces q^2 into dyadic source.
            assert pow(2,2**t*p,p*p)==p*p-1
        if t%2==0:assert (b+1)%9==0
        else:assert (b+1)%3==0 and (b+1)%9!=0
        print("FERMAT_CERT",t,"bits",F.bit_length(),"bad",b)
    assert 257+1==2*3*43 and 43+1==4*11
    assert 641+1==2*3*107 and 107%3==2
    assert all(prime_by_trial(p) and p%3==2 for p in (41,101))
    assert all(pow(2,50,p)==p-1 for p in (41,101))
    assert 41+1==2*3*7 and 101+1==2*3*17
    for odd in (1,3,5,7,9,11,25):
        a=50*odd
        assert all(pow(2,a,p)==p-1 for p in (41,101))
        assert v(2**a+1,5)>=3
    assert 2**10+1==5**2*41
    for u in (5,15,25,45,75,125,175,225,405,625):
        assert v(4**u+1,5)==1+v(u,5)
        assert pow(2,2*u,41)==40
    assert 5**2+1==2*13 and 13+1==2*7
    assert 5**4+1==2*313 and 313+1==2*157
    assert 157+1==2*79
    print("UNIFORM_SOURCE_V5_LE_2_OBSTRUCTION_41_101_ACCEPTED")
    print("FERMAT_ROOT_LOCK_EXACT_ARITHMETIC_ACCEPTED")
    print("ORIGINAL_ERDOS1052_H2_STILL_OPEN")

if __name__=="__main__":main()
