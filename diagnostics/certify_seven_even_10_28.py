#!/usr/bin/env python3
"""Exact certificates for 7 x 10 x 10 and 7 x 28 x 28 and their width-two borders.
The square witnesses are binary, the borders are over GF(11).
All arithmetic is integer; the rank computations are not Lean proofs.
"""
import random
from certify_seven_odd_13_15_17_gf2 import critical, full_rows, rank

BASE_SEEDS = {10: 20261135, 28: 20261129}

def base_factors(m):
    rng = random.Random(BASE_SEEDS[m] + 100*m)
    r = critical(m)
    return tuple((x,rng.randrange(1,1<<m),rng.randrange(1,1<<m))
                 for x in rng.sample(range(1,128),r))

def border_factors(m):
    import numpy as np
    p=11; b=critical(m)
    rng=np.random.default_rng(20261129)
    ox=rng.integers(p,size=(b,7))
    oy=rng.integers(p,size=(b,m))
    oz=rng.integers(p,size=(b,m))
    ny=rng.integers(p,size=(7,m))
    nz=rng.integers(p,size=(7,m))
    sy=np.arange(7); sz=rng.permutation(7)
    return ox,oy,oz,ny,nz,sy,sz

def border_matrix(m):
    import numpy as np
    p=11; b=critical(m)
    ox,oy,oz,ny,nz,sy,sz=border_factors(m)
    Y=np.column_stack([np.ones(7,dtype=int),sy,ny])
    Z=np.column_stack([np.ones(7,dtype=int),sz,nz])
    X=np.eye(7,dtype=int)
    n=m+2; d=7+2*n
    rows=[(i,j,k) for i in range(7) for j in range(n)
          for k in range(n) if j<2 or k<2]
    A=np.zeros((len(rows),7*d+4*b),dtype=np.int64)
    for r,(i,j,k) in enumerate(rows):
        for t in range(7):
            s=t*d
            A[r,s+i]=Y[t,j]*Z[t,k]%p
            A[r,s+7+j]=X[t,i]*Z[t,k]%p
            A[r,s+7+n+k]=X[t,i]*Y[t,j]%p
        s=7*d
        if j<2<=k: A[r,s+j::4]=ox[:,i]*oz[:,k-2]%p
        if k<2<=j: A[r,s+2+k::4]=ox[:,i]*oy[:,j-2]%p
    return A

def right_inverse(A,p=11):
    import numpy as np
    n,m=A.shape
    V=np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1).astype(np.int64)
    piv=[];r=0
    for c in range(m):
        ids=np.flatnonzero(V[r:,c])
        if not len(ids): continue
        k=r+ids[0]
        V[[r,k]]=V[[k,r]]
        V[r,:]=V[r,:]*pow(int(V[r,c]),-1,p)%p
        coef=V[:,c].copy();coef[r]=0
        V=(V-coef[:,None]*V[r,:])%p
        piv.append(c);r+=1
        if r==n: break
    assert r==n,(r,n)
    B=np.zeros((m,n),dtype=np.int64)
    B[piv,:]=V[:,m:]
    assert np.array_equal(A@B%p,np.eye(n,dtype=np.int64))
    return B

def main():
    for m in (10,28):
        f=base_factors(m);rows=full_rows(m,f)
        assert len(f)==critical(m)
        r=rank(rows); assert r==7*m*m
        print(f"EVEN_BASE_GF2 m={m} terms={len(f)} rows={len(rows)} cols={len(f)*(7+2*m)} rank={r}",flush=True)
        A=border_matrix(m); B=right_inverse(A)
        assert A.shape==(28*(m+1),7*(7+2*(m+2))+4*len(f))
        print(f"EVEN_BORDER_GF11_RIGHT_INVERSE m={m} rows={A.shape[0]} cols={A.shape[1]} all_product_entries_verified={A.shape[0]**2}",flush=True)
    print("EXACT_ARITHMETIC_ONLY_NOT_LEAN_ACCEPTANCE",flush=True)

if __name__=="__main__":main()
