#!/usr/bin/env python3
"""Exact GF(3) parametric d=5 grid-cell proof for a growing a and m.

The base 7×85×85 certificate uses the same 33 GF3 rank-one points as
the existing fork branch research/seven-85-grid-gf3-20261129;
each first mode W has 7 coordinates and each local short mode
has d=5. The first 17 points are U-groups and the last 16
points are V-groups; their distinguished group is shared.

For each t>=0 a=7+5t, g=17+12t, m=5g, r=g². The local
derivative is an exact direct sum of the base 175×177 matrix
and t copies of a fixed 125×125 invertible GF3 gadget.
Full right inverses are independently reconstructed for
the gadget and t=0..3. This exact arithmetic test does not,
by itself, provide Lean kernel acceptance for all t.
"""
from __future__ import annotations

OLD = ((2107,40,81),
  (164,0,13),
  (391,0,181),
  (1729,0,171),
  (2166,0,64),
  (1993,0,28),
  (2133,0,117),
  (679,0,70),
  (739,0,190),
  (811,0,77),
  (1088,0,108),
  (478,0,146),
  (134,0,34),
  (357,0,174),
  (1048,0,167),
  (1702,0,84),
  (3,0,114),
  (1669,63,0),
  (572,36,0),
  (1364,137,0),
  (1227,36,0),
  (917,20,0),
  (1946,69,0),
  (898,61,0),
  (1723,31,0),
  (1632,184,0),
  (1210,154,0),
  (1905,128,0),
  (527,5,0),
  (8,174,0),
  (182,115,0),
  (95,218,0),
  (1061,74,0))
GADGET = ((153,19,181,182),
  (241,85,241,102),
  (62,213,134,177),
  (155,84,208,6),
  (71,31,205,193),
  (99,52,236,65),
  (233,99,43,89),
  (102,176,223,162),
  (193,69,53,178),
  (177,6,93,8),
  (157,66,118,201),
  (105,219,14,217))

def unpack(word: int,n: int):
    return tuple((word//3**i)%3 for i in range(n))

def add(A,B):
    a,b=A; c,d=B
    ones=(a&~(c|d))|(c&~(a|b))|(b&d)
    twos=(b&~(c|d))|(d&~(a|b))|(a&c)
    assert not (ones&twos)
    return ones,twos

def neg(A):
    return A[1],A[0]

def gf3_inverse(rows, cols):
    n=len(rows)
    aug=[(o|(1<<(cols+i)),t) for i,(o,t) in enumerate(rows)]
    pivots=[]
    rank=0
    for col in range(cols):
        if rank==n: break
        bit=1<<col
        idx=next((i for i in range(rank,n) if (aug[i][0]|aug[i][1])&bit),None)
        if idx is None:continue
        aug[rank],aug[idx]=aug[idx],aug[rank]
        if aug[rank][1]&bit:aug[rank]=neg(aug[rank])
        assert aug[rank][0]&bit
        for i in range(n):
            if i==rank:continue
            if aug[i][0]&bit:aug[i]=add(aug[i],neg(aug[rank]))
            elif aug[i][1]&bit:aug[i]=add(aug[i],aug[rank])
        pivots.append(col)
        rank+=1
    assert rank==n,('rank-deficient',rank,n)
    mask=(1<<n)-1
    B=[((aug[i][0]>>cols)&mask,(aug[i][1]>>cols)&mask)
       for i in range(n)]
    for i,(o,t) in enumerate(rows):
        result=(0,0)
        for k,c in enumerate(pivots):
            bit=1<<c
            if o&bit:result=add(result,B[k])
            elif t&bit:result=add(result,neg(B[k]))
        assert result==(1<<i,0),('inverse-failed',i)
    return rank,n*n




def factors(t:int):
    a=7+5*t
    g=17+12*t
    U,V=[],[]
    for l in range(17):
        p=OLD[l]
        q=OLD[0 if l==0 else 16+l]
        U.append((unpack(p[2],5),unpack(p[0],7)+(0,)*(5*t)))
        V.append((unpack(q[1],5),unpack(q[0],7)+(0,)*(5*t)))
    for block in range(t):
        pre=(0,)*(7+5*block)
        post=(0,)*(5*(t-block-1))
        for aa,bb,cc,dd in GADGET:
            U.append((unpack(bb,5),pre+unpack(cc,5)+post))
            V.append((unpack(aa,5),pre+unpack(dd,5)+post))
    assert len(U)==len(V)==g
    return U,V,a,g

def local_rows(t:int):
    U,V,a,g=factors(t)
    n=25*a
    cols=10*g+a
    aa0=unpack(OLD[0][1],5)
    bb0=unpack(OLD[0][2],5)
    matrix=[]
    for i in range(5):
        for j in range(5):
            for k in range(a):
                one=two=0
                for l,(bb,cc) in enumerate(U):
                    value=bb[j]*cc[k]%3
                    col=5*l+i
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                for l,(aa,cc) in enumerate(V):
                    value=aa[i]*cc[k]%3
                    col=5*g+5*l+j
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                value=aa0[i]*bb0[j]%3
                col=10*g+k
                if value==1: one|=1<<col
                if value==2: two|=1<<col
                assert (one&two)==0
                matrix.append((one,two))
    assert len(matrix)==n
    return matrix,cols

def gadget_rows():
    aa0=unpack(OLD[0][1],5)
    bb0=unpack(OLD[0][2],5)
    matrix=[]
    for i in range(5):
        for j in range(5):
            for k in range(5):
                one=two=0
                value=aa0[i]*bb0[j]%3
                col=k
                if value==1: one|=1<<col
                if value==2: two|=1<<col
                for l,(aa,bb,cc,dd) in enumerate(GADGET):
                    value=unpack(bb,5)[j]*unpack(cc,5)[k]%3
                    col=5+5*l+i
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                for l,(aa,bb,cc,dd) in enumerate(GADGET):
                    value=unpack(aa,5)[i]*unpack(dd,5)[k]%3
                    col=5+5*len(GADGET)+5*l+j
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                assert (one&two)==0
                matrix.append((one,two))
    assert len(matrix)==125
    return matrix

def support(t:int):
    U,V,a,g=factors(t)
    for l in range(g):
        owner=0 if l<17 else 1+(l-17)//12
        for _,vec in (U[l],V[l]):
            for k,value in enumerate(vec):
                block=0 if k<7 else 1+(k-7)//5
                assert value==0 or owner==block,('off-block support',t,l,k)
    return True

def main():
    assert len(OLD)==33 and len(GADGET)==12
    assert unpack(OLD[0][1],5)==(1,1,1,1,0)
    assert unpack(OLD[0][2],5)==(0,0,0,0,1)
    rank,checked=gf3_inverse(gadget_rows(),125)
    print('D5_GADGET 125x125 full GF3 rank',rank,
          'right_inverse_entries',checked,flush=True)
    for t in range(4):
        assert support(t)
        rows,cols=local_rows(t)
        rank,verified=gf3_inverse(rows,cols)
        a=7+5*t
        g=17+12*t
        m=5*g
        assert a+2*m-2==25*a
        assert (a*m*m+(a+2*m-2)-1)//(a+2*m-2)==g*g
        assert rank==25*a
        print(f'D5_GRID t={t} a={a} m={m} r={g*g} '
              f'local={len(rows)}x{cols} full_rank={rank} '
              f'inverse_entries={verified}',flush=True)
    print('D5_BLOCK_DIAGONAL_COMPUTATION_AUDITED')
    print('INFINITE_D5_GROWTH_REQUIRES_SYMBOLIC_SUPPORT_PROOF')

if __name__=='__main__':
    main()
