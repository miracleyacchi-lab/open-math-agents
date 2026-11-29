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

def main():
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
