"""Integer/rational regression of the charged-prefix cap; not a proof of H2."""
from fractions import Fraction
from math import prod
import json

def floor_log5(n):
    assert n >= 1
    k = 0
    while 5 ** (k+1) <= n:
        k += 1
    return k

def cap(X, Y, m, h0=0, t0=0):
    assert 0 <= m <= Y-h0 and X >= 1
    z = X+t0
    for i in range(m):
        z = 2*z+floor_log5(Y-h0-i)
    return z

checks = {'target_gap':0, 'geometric_tail':0, 'integer_cost':0, 'charged_recurrence':0, 'real_five_forest':0}
# Universal gap for every integral positive numerator difference d.
for z in range(1,21):
    for excess in range(1,16):
        e=z+excess
        for d in (1,2,3,7,25,125,5**z):
            delta=Fraction(d,5**z)
            actual=(delta-Fraction(1,5**e))/(1+Fraction(1,5**e))
            assert actual >= Fraction(2,3*5**z)
            checks['target_gap']+=1
# First prime just above the upper cutoff: the exact binomial tail is too small.
# The algebraic geometric-tail inequality supplies all larger p, not a finite cutoff.
for z in range(1,13):
    for r in range(1,81):
        P=Fraction(r)*(1+Fraction(3,2)*5**z)
        p=P.numerator//P.denominator+1
        assert Fraction(p+1,p)**r < 1+Fraction(2,3*5**z)
        assert p > r
        assert Fraction(p+1,p)**r <= Fraction(p,p-r)
        assert P+1 <= 2*r*5**z
        checks['geometric_tail']+=1
        for h in range(1, min(12,(2*r*5**z).bit_length())):
            # p+1 >= 2^h*5^t. Test the largest compatible t (smaller t automatic).
            N=(2*r*5**z)//2**h
            if N:
                t=floor_log5(N)
                assert t <= z+floor_log5(r)
                checks['integer_cost']+=1
# Exhaustively verify arbitrary allowed small increments and arbitrary positions of
# zero charges with a dynamic program tracking maximal reachable z.
for X in range(1,8):
    for Y in range(1,11):
        states={0:X}
        for j in range(Y):
            r=Y-j
            new=dict(states)
            for m,z in states.items():
                # Max positive increment, all lower increments dominated monotonically.
                nz=2*z+floor_log5(r)
                new[m+1]=max(new.get(m+1,0),nz)
                checks['charged_recurrence']+=1
            states=new
        for m,z in states.items():
            assert z==cap(X,Y,m)
            assert z<=2**m*X+(2**m-1)*floor_log5(Y)
# Actual complete five-side forests of the known examples, outside H2 e>=41.
# Every label and its children are explicitly factored, not a new solution.
examples=[(1,1,[3]),(2,2,[7,13]),(4,3,[79,157,313])]
for e,X,P in examples:
    source=5**e+1
    H=T=0; R=set(); used=set(); F=Fraction(1)
    Y=0; total_t=0
    for p in P:
        q=p+1; h=t=0
        while q%2==0: q//=2; h+=1
        while q%5==0: q//=5; t+=1
        Y+=h; total_t+=t
    assert X+total_t==e and 2**Y<=5**X<2**(Y+1)
    m=0
    for p in P:
        q=p+1; h=t=0
        while q%2==0: q//=2; h+=1
        while q%5==0: q//=5; t+=1
        C={v for v in R if q%v==0}
        assert prod(C)==q
        z=X+T; r=Y-H
        assert F==Fraction(2**H*5**T,prod(R))
        target=Fraction(2**(Y+1),5**X)
        d=2**(Y+1-H)*prod(R)-5**z
        assert d>=1 and target/F-1==Fraction(d,5**z)
        if t:
            assert t<=z+floor_log5(r)
            m+=1
        R=(R-C)|{p}; H+=h; T+=t; F*=Fraction(p+1,p)
    assert 2*prod(R)==source and F==Fraction(2**(Y+1)*5**(e-X),5**e+1)
    assert e<=cap(X,Y,m)
    checks['real_five_forest']+=1
print(json.dumps({'status':'PASS','checks':checks,'scope':'Arithmetic regressions and known controls only; no H2 solution or Lean acceptance.'},indent=2,sort_keys=True))
