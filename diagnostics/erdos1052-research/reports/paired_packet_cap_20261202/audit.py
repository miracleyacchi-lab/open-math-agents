"""Exact checks for paired-packet and multiplicative-defect bounds. Python stdlib.
Finite tests are regression checks of the accompanying universal proof, not H2 enumeration.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
import json


def odd_prime(n):
    return n >= 3 and n % 2 and all(n % d for d in range(3, isqrt(n)+1, 2))


def norm(x):
    assert x > 0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/F(2)**k
    while y<1: y*=2;k-=1
    while y>=2: y/=2;k+=1
    assert 1<=y<2
    return k,y


def pair_gap(b,q,C):
    assert b in (1,2,4) and odd_prime(q) and C>=0
    A=F((5**b+1)**q, 5**(b*q)+1)
    assert 1<A<2**(q-1)
    lower=F(1)
    for c in range(-C,C+1):
        _,v=norm(A/F(5)**c)
        assert 1<v<2
        lower=min(lower,(v-1)/v,(2-v)/2)
    # choose a dyadic lower gap (strictly positive)
    k,v=norm(lower)
    gap=F(2)**k
    assert 0<gap<=lower
    R=2
    while F(2*q,5**(b*R))/(1-F(1,5**b))>gap/2:
        R+=1
    assert R>=2
    return A,gap,R


def omega_cap(b,q,C,M):
    A,g,R=pair_gap(b,q,C)
    B=(2*(q-1)/g).__floor__()
    k=(1+M+B).bit_length()-1
    small=sum(odd_prime(p) and p!=q for p in range(3,R))
    return {'b':b,'anchor_q':q,'charge_difference_cap':C,'bad_pair_cap':M,
            'gap':str(g),'R':R,'large_other_prime_count_cap':k,
            'omega_cap':1+small+k,'small_other_primes_cap':small}


def divisors_squarefree(ps):
    return [(prod(xs),(-1)**(len(ps)-len(xs))) for k in range(len(ps)+1) for xs in combinations(ps,k)]


def packet(b,ps):
    v=F(1)
    for d,mu in divisors_squarefree(ps):
        v*=F(5**(b*d)+1)**mu
    assert v.denominator==1 and v>1
    return v.numerator


def pair_identity(b,q,rs):
    d=prod(rs)
    D=packet(b,rs); QD=packet(b,[q,*rs])
    R=F(1)
    for f,mu in divisors_squarefree(rs):
        R*=F(5**(b*q*f)+1,(5**(b*f)+1)**q)**mu
    # Exact rational product after cancellation of leading powers.
    assert F(QD,D**(q-1))==R
    # Verify exact near-constant multiplicative relation.  This is a
    # regression of the universal logarithmic geometric-tail estimate.
    A=F((5**b+1)**q,5**(b*q)+1)
    main=A**(-(-1)**len(rs))
    corr=R/main
    # Each factor ratio lies between 1/(1+x)^q and (1+x)^q;
    # compare to the actual finite product, not a floating log.
    envelope=prod((F(5**(b*f)+1,5**(b*f))**q for f,_ in divisors_squarefree(rs) if f>1), start=F(1))
    assert 1/envelope<=corr<=envelope
    return 1


def defect_gap_controls():
    checks=0
    for C in range(0,21):
        bound=F(1,2*5**C)
        for c in range(-C,C+1):
            for z in range(-3*C-4,3*C+5):
                x=F(2)**z*F(5)**c
                if x==1:continue
                # |log2 x| >= |x-1|/max(1,x)
                assert abs(x-1)/max(1,x)>=bound
                checks+=1
    return checks


def run_length_controls():
    checks=0
    for b in (1,2,4):
        for q in (3,5,7,11,13):
            for j in range(1,4):
                d=b*(q-1)*q**(j-1)
                # test deficits, not all exponentially many actual exponents
                for Z in sorted({1,2,min(5,d),d//2,d}):
                    if not 1<=Z<=d:continue
                    p5=5**Z
                    H=p5.bit_length()
                    for h in (max(1,H-1),H):
                        if not 2**h<2*p5:continue
                        v=F(2**h,p5)
                        assert v!=1
                        g=abs(v-1)/max(1,v)
                        assert g>=F(1,2*5**d)
                        # Consecutive zero-defect run length bound using q^L.
                        assert q**(1+3*d)>2*5**d
                        checks+=1
    return checks


def anchored_pure_example():
    # Use the earlier proved 3-free pure forest bound U0, not the weaker
    # 1024/705 majorant.  Its proof is linked in README.
    b=4;q=653
    U=F(767725404160,576249850323)
    A,g,R=pair_gap(b,q,0)
    assert g>=F(1,4) and R<=3
    # For every other odd prime r, the two pure packets r,qr have
    # total log2-ratio >= g/[2(q-1)].
    Q=(5**(b*q)+1)//(5**b+1)
    assert Q*(5**b+1)==5**(b*q)+1 and Q%2==1 and Q>1
    ratio=F(1<<Q.bit_length(),Q)
    assert 1<ratio<=U
    spare=2*(U/ratio-1) # upper bound on log2(U/ratio)
    cost=g/(2*(q-1))
    assert spare<cost
    # Exclude q^2 (any higher multiplicity contains this packet).
    Q2=(5**(b*q*q)+1)//(5**(b*q)+1)
    assert Q2%2==1 and Q2*(5**(b*q)+1)==5**(b*q*q)+1
    assert (1<<Q2.bit_length())*U.denominator>Q2*U.numerator
    # Optional stronger bound: old path-31 envelope was 256/243.
    # If path 31->61->487 extends, 2*487-1=973=7*139 is composite;
    # next >=3895 for odd h>=3, or >=6817 for a branch.  Earlier
    # two cases have caps 28/27 and 224/213.  A whole-path cap follows.
    assert 2*487-1==7*139 and 8*487-1==3895 and 2*487*7-1>=3895
    U31=max(F(28,27),F(224,213),F(512,487)*F(3896,3894))
    U1=U/F(256,243)*U31
    assert U1<U and ratio>U1
    # e=4u with q|u, all residual packets pure, 3-free: first cap e=2612;
    # U1 actually excludes even that branch directly (no factorization claim).
    return {'q':q,'b':b,'pair_gap':str(g),'R':R,'Q_bit_length':Q.bit_length(),
            'Q2_bit_length':Q2.bit_length(),'spare_lt_1_over_10000':spare<F(1,10000),
            'pair_cost_lower':str(cost),'q2_ratio_exceeds_U0':True,
            'conditional_e_cap':b*q,'U0':str(U),'U31_new':str(U31),'U1':str(U1),
            'q_packet_ratio_exceeds_U1':True}


def main():
    caps=[omega_cap(b,q,C,M) for b in (1,2,4) for q in (3,5,7,11,17,101,653,1009) for C in (0,1,4,8) for M in (0,5)]
    # Actual cyclotomic identity checks small enough to materialize all powers.
    count=0
    ps=(3,5,7,11,13)
    for b in (1,2,4):
        for q in ps:
            for k in (1,2):
                for rs in combinations([p for p in ps if p!=q],k):
                    count+=pair_identity(b,q,list(rs))
    out={'status':'PAIRED_PACKET_AND_DEFECT_CAP_REGRESSIONS_ACCEPTED',
         'explicit_omega_caps':caps,'pair_identity_checks':count,
         'defect_gap_checks':defect_gap_controls(),'run_length_checks':run_length_controls(),
         'anchored_pure_example':anchored_pure_example(),
         'lean_kernel_new_acceptance':0,'scope':'Conditional theorems; original H2 open. No prime size cutoff assumed in proofs.'}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
