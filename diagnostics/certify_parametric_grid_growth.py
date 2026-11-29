#!/usr/bin/env python3
"""Exact GF(3) grid-cell 4-axis/3-group parametric extension.

The nine old rank-one grid-cell factors are literal copies of
SixSliceCertificate.GridCell in the published upstream R1.H2.R2.lean.
Every step appends 4 first-mode coordinates and 3 groups with disjoint
third-factor supports. A fixed 16x16 gadget adds full rank to the
base 24x26 local tangent Jacobian.

The script independently recomputes the gadget entries and its fixed
right inverse, the 24x26 base and its finite extensions through t=9,
and verifies A*B=I using exact bitpacked GF3 arithmetic. The
symbolic all-t conclusion follows only after the block-support
induction; it is NOT asserted to have been Lean-checked.
"""
from __future__ import annotations

GRIDCELL = (
 (2,0,0,0,0,2,1,1,2,1),
 (1,1,2,1,2,1,0,0,2,2),
 (1,0,1,1,0,1,0,0,1,0),
 (0,0,1,0,2,2,0,0,2,2),
 (0,0,0,1,2,2,0,0,0,1),
 (2,2,1,0,0,0,0,1,0,0),
 (0,1,2,0,2,1,2,1,0,0),
 (2,2,1,0,1,0,2,0,0,0),
 (1,1,2,1,0,2,1,2,0,0),
)

# Each new group supplies (a_l, b_l, c_l, c'_l).
GADGET = (
 ((1,0),(1,1),(2,0,1,1),(1,2,1,2)),
 ((2,0),(0,1),(2,1,0,1),(1,2,0,0)),
 ((2,1),(1,0),(0,2,2,2),(0,0,1,1)),
)
GADGET_ROWS = (
 1122095,662667,9638208,9697293,3367414,1949349,
 28875051,29052945,488,39372,4822596,4822632,
 4861,2190,14349159,14351364,
)
GADGET_INVERSE = (
 34963569,35488449,4481891,4363793,26874504,
 24748092,32794834,24210090,26874188,27438102,
 413388,17518679,4671803,11952238,2388932,40114318,
)

def ternary(word, i):
    return word//(3**i)%3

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

def gadget_row(i,j,k):
    a0=(1,1); b0=(2,1)
    row=[a0[i]*b0[j]*int(k==z)%3 for z in range(4)]
    for a,b,c,cc in GADGET:
        row.extend([b[j]*c[k]*int(i==ii)%3 for ii in range(2)])
    for a,b,c,cc in GADGET:
        row.extend([a[i]*cc[k]*int(j==jj)%3 for jj in range(2)])
    assert len(row)==16
    return row

def gadget_check():
    matrix=[gadget_row(i,j,k) for i in range(2) for j in range(2)
            for k in range(4)]
    assert tuple(sum(v*3**j for j,v in enumerate(row))
                 for row in matrix)==GADGET_ROWS
    for i in range(16):
        for j in range(16):
            x=sum(matrix[i][k]*ternary(GADGET_INVERSE[k],j)
                  for k in range(16))%3
            assert x==int(i==j)
    print('GRID_GADGET_GF3_EXACT 16x16; inverse checked 256 entries',flush=True)

def factors(t):
    a=6+4*t;g=5+3*t
    U=[];V=[]
    for l in range(5):
        index=0 if l==0 else 4+l
        U.append((GRIDCELL[l][8:10],GRIDCELL[l][:6]+(0,)*(4*t)))
        V.append((GRIDCELL[index][6:8],GRIDCELL[index][:6]+(0,)*(4*t)))
    for block in range(t):
        prefix=(0,)*(6+4*block)
        suffix=(0,)*(4*(t-1-block))
        for aa,bb,cc,dd in GADGET:
            U.append((bb,prefix+cc+suffix))
            V.append((aa,prefix+dd+suffix))
    assert len(U)==len(V)==g
    assert U[0][0]==(2,1) and V[0][0]==(1,1)
    return U,V,a,g

def local_jacobian(t):
    U,V,a,g=factors(t)
    rows=[]
    for i in range(2):
        for j in range(2):
            for k in range(a):
                ones=twos=0
                for l,(b,c) in enumerate(U):
                    v=(b[j]*c[k])%3
                    col=2*l+i
                    if v==1:ones|=1<<col
                    elif v==2:twos|=1<<col
                for l,(aa,cc) in enumerate(V):
                    v=(aa[i]*cc[k])%3
                    col=2*g+2*l+j
                    if v==1:ones|=1<<col
                    elif v==2:twos|=1<<col
                v=V[0][0][i]*U[0][0][j]%3
                col=4*g+k
                if v==1:ones|=1<<col
                elif v==2:twos|=1<<col
                rows.append((ones,twos))
    assert len(rows)==4*a
    return rows,4*g+a

def support_check(t):
    U,V,a,g=factors(t)
    for l in range(g):
        block=0 if l<5 else 1+(l-5)//3
        for _,vector in (U[l],V[l]):
            for k,value in enumerate(vector):
                pos=0 if k<6 else 1+(k-6)//4
                assert value==0 or block==pos
    return True

def main():
    assert len(GRIDCELL)==9
    assert GRIDCELL[0][6:8]==(1,1)
    assert GRIDCELL[0][8:10]==(2,1)
    gadget_check()
    for t in range(10):
        assert support_check(t)
        rows,cols=local_jacobian(t)
        rank,checked=gf3_inverse(rows,cols)
        a=6+4*t;g=5+3*t;m=2*g
        assert a+2*m-2==4*a
        assert (a*m*m+(a+2*m-2)-1)//(a+2*m-2)==g*g
        assert rank==4*a
        print(f'GRID_PARAMETRIC t={t} a={a} m={m} r={g*g} '
              f'local_tangent={len(rows)}x{cols} GF3_rank={rank} '
              f'right_inverse_entries={checked}',flush=True)
    print('GRID_BLOCK_GROWTH_FINITE_AUDIT_SUCCESS')
    print('INFINITE_CLOSURE_DEPENDS_ON_SYMBOLIC_DIRECT_SUM_LEMMA')

if __name__=='__main__':main()
