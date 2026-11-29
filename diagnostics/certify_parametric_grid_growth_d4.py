#!/usr/bin/env python3
"""Exact GF(3) all-four-axes growth by one 128×128 local grid gadget.

For each t>=0 define a=10+8t, g=19+15t, m=4g.
Published private SixSliceTensor.Grid.spans_of_cell glues any local
full-row-rank d=4, s=1 cell certificate into a full-rank global
a×m×m tensor with r=g² points. The old local witness has 37 rank-one
points (19 U groups and 19 V groups, sharing the 0th).
The new GF3 gadget has 15 groups, 8 new coordinates, exactly 128 rows
and 128 columns. The literal integers encode the factors in base3.

A single arbitrary-t proof uses block-support direct sum J0 ⊕ E^t.
This program independently constructs exact modular right inverses
for t=0..3 and E; it does not claim Lean kernel acceptance.
"""
from __future__ import annotations

OLD = ((433,40,55),
  (19442,0,17),
  (44354,0,11),
  (443,0,19),
  (16751,0,69),
  (30290,0,30),
  (21842,0,48),
  (2364,0,36),
  (11291,0,38),
  (25173,0,9),
  (42084,0,68),
  (6670,0,79),
  (57718,0,76),
  (19092,0,41),
  (49778,0,60),
  (38062,0,34),
  (1071,0,14),
  (13088,0,75),
  (51325,0,77),
  (38694,51,0),
  (27403,39,0),
  (21019,48,0),
  (24054,32,0),
  (41002,46,0),
  (13492,4,0),
  (14629,72,0),
  (11688,53,0),
  (35703,74,0),
  (57254,20,0),
  (17844,28,0),
  (55132,53,0),
  (53212,70,0),
  (4478,34,0),
  (31872,45,0),
  (16077,65,0),
  (30820,34,0),
  (52964,7,0))
GADGET = ((19,19,3880,653),
  (44,10,3510,1960),
  (24,71,2196,5532),
  (76,69,3956,4175),
  (31,25,5271,5980),
  (24,28,396,3008),
  (18,19,5191,4318),
  (20,46,3244,889),
  (32,65,4033,6043),
  (38,57,2588,6305),
  (57,8,4201,3224),
  (59,25,938,4069),
  (16,60,537,2765),
  (63,56,1610,2752),
  (3,60,168,6539))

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
    a=10+8*t
    g=19+15*t
    U,V=[],[]
    for l in range(19):
        p=OLD[l]
        q=OLD[0 if l==0 else 18+l]
        U.append((unpack(p[2],4),unpack(p[0],10)+(0,)*(8*t)))
        V.append((unpack(q[1],4),unpack(q[0],10)+(0,)*(8*t)))
    for block in range(t):
        pre=(0,)*(10+8*block)
        post=(0,)*(8*(t-block-1))
        for aa,bb,cc,dd in GADGET:
            U.append((unpack(bb,4),pre+unpack(cc,8)+post))
            V.append((unpack(aa,4),pre+unpack(dd,8)+post))
    assert len(U)==len(V)==g
    return U,V,a,g

def local_rows(t:int):
    U,V,a,g=factors(t)
    n=16*a
    cols=8*g+a
    aa0=unpack(OLD[0][1],4)
    bb0=unpack(OLD[0][2],4)
    matrix=[]
    for i in range(4):
        for j in range(4):
            for k in range(a):
                one=two=0
                for l,(bb,cc) in enumerate(U):
                    value=bb[j]*cc[k]%3
                    col=4*l+i
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                for l,(aa,cc) in enumerate(V):
                    value=aa[i]*cc[k]%3
                    col=4*g+4*l+j
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                value=aa0[i]*bb0[j]%3
                col=8*g+k
                if value==1: one|=1<<col
                if value==2: two|=1<<col
                assert (one&two)==0
                matrix.append((one,two))
    assert len(matrix)==n
    return matrix,cols

def gadget_rows():
    aa0=unpack(OLD[0][1],4)
    bb0=unpack(OLD[0][2],4)
    matrix=[]
    for i in range(4):
        for j in range(4):
            for k in range(8):
                one=two=0
                value=aa0[i]*bb0[j]%3
                col=k
                if value==1: one|=1<<col
                if value==2: two|=1<<col
                for l,(aa,bb,cc,dd) in enumerate(GADGET):
                    value=unpack(bb,4)[j]*unpack(cc,8)[k]%3
                    col=8+4*l+i
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                for l,(aa,bb,cc,dd) in enumerate(GADGET):
                    value=unpack(aa,4)[i]*unpack(dd,8)[k]%3
                    col=8+4*len(GADGET)+4*l+j
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                assert (one&two)==0
                matrix.append((one,two))
    assert len(matrix)==128
    return matrix

def support(t:int):
    U,V,a,g=factors(t)
    for l in range(g):
        owner=0 if l<19 else 1+(l-19)//15
        for _,vec in (U[l],V[l]):
            for k,value in enumerate(vec):
                block=0 if k<10 else 1+(k-10)//8
                assert value==0 or owner==block,('off-block support',t,l,k)
    return True

def main():
    assert len(OLD)==37 and len(GADGET)==15
    assert unpack(OLD[0][1],4)==(1,1,1,1)
    assert unpack(OLD[0][2],4)==(1,0,0,2)
    n,entries=gf3_inverse(gadget_rows(),128)
    print('D4_GADGET 128x128 rank',n,'inverse entries',entries,flush=True)
    for t in range(4):
        assert support(t)
        rows,cols=local_rows(t)
        rank,verified=gf3_inverse(rows,cols)
        a=10+8*t
        g=19+15*t
        m=4*g
        assert a+2*m-2==16*a
        assert (a*m*m+(a+2*m-2)-1)//(a+2*m-2)==g*g
        assert rank==16*a
        print(f'D4_GRID t={t} a={a} m={m} r={g*g} '
              f'local={len(rows)}x{cols} full_rank={rank} '
              f'inverse_entries={verified}',flush=True)
    print('D4_BLOCK_DIAGONAL_COMPUTATION_AUDITED')
    print('INFINITE_4_MODE_GROWTH_REQUIRES_SYMBOLIC_SUPPORT_PROOF')

if __name__=='__main__':
    main()
