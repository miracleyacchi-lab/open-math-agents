"""Exact rational-interval witness: two irrational ray products can cancel.
This is a relaxed INTEGER model, not a prime forest or H2 solution.
"""
from fractions import Fraction as Q
from math import isqrt
import json
X=20; Y=(5**X).bit_length()-1; target=Q(5**X,2**Y)
C=Q(256)/target
# Exact interval, S=sqrt(2)/2 and U=31-C/(7-S).
lo,hi=Q(707,1000),Q(708,1000)
assert 2*lo*lo<1<2*hi*hi
u=lambda s: Q(31)-C/(7-s)
assert 0<u(hi)<u(lo)<1
# This proves S,U irrational (if U rational then S=7-C/(31-U) rational).
# And intervals (6,7), (30,31) cannot meet after scaling by any power of 2.
assert 4*7<30 and 8*6>31
# Recover binary prefixes exactly using two-sided intervals.
n=192; guard=32; scale=2**(n+guard)
a=isqrt(scale*scale//2)
L,R=Q(a,scale),Q(a+1,scale)
assert 2*L*L<1<2*R*R
UL,UR=u(R),u(L)
def extract(l,r):
    ll=l*2**n; rr=r*2**n
    k=ll.numerator//ll.denominator
    assert k==rr.numerator//rr.denominator
    return k

def ray(p0,bits):
    p=p0; last=0; terms=[p0]; positions=[]; H=(p0+1).bit_length()-1
    partial=Q(p0+1,p0)
    for j in range(1,n+1):
        if (bits>>(n-j))&1:
            q=2**(j-last)*p-1
            assert q>p and q%2==1 and q+1==2**(j-last)*p
            positions.append(j); terms.append(q)
            partial*=Q(q+1,q)
            assert partial==Q((p0+1)*2**j,q)
            p,last=q,j
    return terms,positions,partial
A,BA,FA=ray(7,extract(L,R)); B,BB,FB=ray(31,extract(UL,UR))
assert set(A).isdisjoint(B)
assert A[:3]==[7,13,51] and 51==3*17
assert FA*FB<target
print(json.dumps({'status':'PASS','X':X,'Y':Y,'target':str(target),'C':str(C),'bits_checked':n,'ray_lengths':[len(A),len(B)],'first_labels':[A[:4],B[:4]],'interval_U': [str(u(hi)),str(u(lo))], 'composite_witness':51,'scope':'Only an odd-integer affine recurrence and limit identity; not prime closure or source balance.'},indent=2,sort_keys=True))
