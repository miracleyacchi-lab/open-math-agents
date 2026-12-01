#!/usr/bin/env python3
"""Independent exact finite arithmetic for 8x33/34 square-tail seeds & borders.

GF(3) small grid (33), GF(2) full tangent (34), GF(11) width-two
border for 33 and 34. Uses the fixed public factor seeds.
Not a Lean proof or an unconditional proof of private theorem matching.
"""
import json,random
import numpy as np
from numba import njit

POINTS = [
[0,2,0,2,2,0,0,2,0,2,2,2,2,2],[1,1,2,1,0,0,2,1,0,0,0,2,0,2],[1,0,1,2,2,0,1,0,0,0,0,0,1,1],
[2,0,1,0,1,1,2,0,0,0,0,1,2,2],[0,2,1,2,0,1,0,1,0,0,0,1,2,0],[0,2,2,1,2,0,0,0,0,0,0,2,0,0],
[0,0,1,0,1,1,1,2,0,0,0,1,0,1],[0,1,1,1,2,1,1,2,0,0,0,2,1,0],[1,1,1,2,2,0,0,2,0,0,0,0,2,2],
[0,1,2,2,0,1,0,0,0,0,0,1,1,0],[1,1,0,1,2,1,2,1,0,0,0,2,0,2],[0,2,2,2,2,2,0,1,2,2,0,0,0,0],
[0,0,2,2,0,2,2,0,2,2,0,0,0,0],[0,0,1,1,2,2,0,2,1,1,2,0,0,0],[0,0,2,0,0,1,1,1,0,0,2,0,0,0],
[2,0,2,2,0,1,0,0,1,1,0,0,0,0],[0,1,0,2,0,2,1,2,1,0,0,0,0,0],[1,0,2,1,1,0,1,0,0,0,1,0,0,0],
[0,1,0,1,0,2,0,1,1,2,1,0,0,0],[1,2,2,0,2,0,2,2,2,1,2,0,0,0],[0,0,1,0,0,0,2,1,0,1,2,0,0,0]
]

@njit
def rank_modp(A, p):
    n,cols=A.shape; r=0
    inv=np.zeros(p,np.int32)
    for x in range(1,p):
        for q in range(1,p):
            if x*q%p==1:
                inv[x]=q;break
    for col in range(cols):
        i=r
        while i<n and A[i,col]==0:i+=1
        if i==n:continue
        if i!=r:
            for c in range(col,cols):
                t=A[i,c];A[i,c]=A[r,c];A[r,c]=t
        q=inv[A[r,col]]
        for c in range(col,cols):A[r,c]=A[r,c]*q%p
        for i in range(r+1,n):
            mul=A[i,col]
            if mul:
                A[i,col]=0
                for c in range(col+1,cols):A[i,c]=(A[i,c]-mul*A[r,c])%p
        r+=1
        if r==n:break
    return r

def small_grid33():
    """Check the EXACT private Grid.LocalSpan matrix (72×74), not a
    larger full 21-point tangent matrix (72×294); the latter by itself
    would not justify the original spans_of_cell lemma.
    """
    a,d,g,p=8,3,11,3
    assert len(POINTS)==2*g-1
    # Original Grid.local setup has 11 U arms, 11 V arms, one center W.
    # The list uses t=0 as the shared center. Points 1..10 are U-only
    # (first short factor zero), points 11..20 V-only (second short zero).
    assert all(not any(v[a:a+d]) for v in POINTS[1:g])
    assert all(not any(v[a+d:a+2*d]) for v in POINTS[g:])
    A=np.zeros((a*d*d,2*g*d+a),dtype=np.int32)
    for k in range(a):
        for i in range(d):
            for j in range(d):
                rowid=(k*d+i)*d+j
                for l in range(g):
                    point=POINTS[l]
                    # U-arm: variable is first short coordinate i,
                    # coefficient b(j)*c(k)
                    A[rowid,l*d+i]=point[a+d+j]*point[k]%p
                for l in range(g):
                    point=POINTS[0] if l==0 else POINTS[g-1+l]
                    # V-arm: variable is second short coordinate j,
                    # coefficient a(i)*c(k)
                    A[rowid,g*d+l*d+j]=point[a+i]*point[k]%p
                point=POINTS[0]
                # Shared center: variable is long coordinate k,
                # coefficient a(i)*b(j)
                A[rowid,2*g*d+k]=point[a+i]*point[a+d+j]%p
    rank=rank_modp(A.copy(),p)
    assert A.shape==(72,74) and rank==72
    print(f'EIGHT33_ORIGINAL_LOCAL_GRID_GF3 rows=72 cols=74 rank={rank} (original Grid.LocalSpan)',flush=True)

def eight34_gf2(seed=20261129):
    a,m,r=8,34,125
    rng=random.Random(seed)
    xs=rng.sample(range(1,1<<a),r)
    points=[(x,rng.randrange(1,1<<m),rng.randrange(1,1<<m)) for x in xs]
    # WARNING: old code calls sample before pairing and then makes calls in iteration, identical.
    # Fixed source used rng.sample(range(1,1<<A),R) inside list comprehension.
    stride=a+2*m
    rows=[0]*(a*m*m)
    for t,(x,y,z) in enumerate(points):
        off=t*stride
        for i in range(a):
            xi=x>>i&1
            for j in range(m):
                yj=y>>j&1
                for k in range(m):
                    zk=z>>k&1
                    mask=((yj&zk)<<i)|((xi&zk)<<(a+j))|((xi&yj)<<(a+m+k))
                    rows[(i*m+j)*m+k]|=mask<<off
    piv={}
    for row in rows:
        while row:
            p=row.bit_length()-1
            if p not in piv:piv[p]=row;break
            row^=piv[p]
    print(f'EIGHT34_DIRECT_GF2 rows={len(rows)} cols={r*stride} rank={len(piv)}',flush=True)
    return len(piv)

def border_factors(m):
    a=8;p=11;seed=20261129
    cases={33:([3]*11,[11]*11),34:([3]*10+[4],[11]*10+[15])}
    sizes,counts=cases[m]
    r=(a*m*m+a+2*m-3)//(a+2*m-2)
    assert sum(sizes)==m and sum(counts)==r
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a))
    Y=np.zeros((r,m),dtype=np.int64);Z=Y.copy()
    t=k=0
    for block_width,n in zip(sizes,counts):
        Y[t:t+n,k:k+block_width]=rng.integers(p,size=(n,block_width))
        Z[t:t+n,k:k+block_width]=rng.integers(p,size=(n,block_width))
        t+=n;k+=block_width
    sy=np.arange(a)
    sz=rng.permutation(a)
    U=np.eye(a,dtype=np.int64)
    V=np.column_stack([np.ones(a,dtype=np.int64),sy,rng.integers(p,size=(a,m))])
    W=np.column_stack([np.ones(a,dtype=np.int64),sz,rng.integers(p,size=(a,m))])
    return X,Y,Z,U,V,W

def border_rank(m):
    a=8;p=11;d=m+2;f=border_factors(m)
    X,Y,Z,U,V,W=f;r=len(X);stride=a+2*d
    rows=[(i,j,k) for i in range(a) for j in range(d) for k in range(d) if j<2 or k<2]
    A=np.zeros((len(rows),a*stride+4*r),dtype=np.int32)
    for q,(i,j,k) in enumerate(rows):
        for t in range(a):
            s=t*stride
            A[q,s+i]=V[t,j]*W[t,k]%p
            A[q,s+a+j]=U[t,i]*W[t,k]%p
            A[q,s+a+d+k]=U[t,i]*V[t,j]%p
        s=a*stride
        if j<2<=k:
            for t in range(r):A[q,s+4*t+j]=X[t,i]*Z[t,k-2]%p
        if k<2<=j:
            for t in range(r):A[q,s+4*t+2+k]=X[t,i]*Y[t,j-2]%p
    assert len(rows)==a*((m+2)**2-m*m)
    rank=rank_modp(A,p)
    print(f'EIGHT_BORDER_GF11 m={m} rows={len(rows)} cols={A.shape[1]} rank={rank} seed=20261129',flush=True)
    return rank,len(rows)

if __name__=='__main__':
    small_grid33()
    k=eight34_gf2()
    assert k==8*34*34,('8x34 failed',k)
    for m in (33,34):
        k,n=border_rank(m)
        assert k==n,(m,k,n)
    print('EIGHT_SQUARE_TAIL_FOUR_FINITE_MODULAR_OBLIGATIONS_EXACT_VERIFIED',flush=True)
    print('GROW_PRIVATE_AXIOMS_AND_LEAN_GLOBAL_INTEGRATION_NOT_CHECKED_IN_THIS_SCRIPT',flush=True)