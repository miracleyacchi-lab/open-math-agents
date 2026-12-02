#!/usr/bin/env python3
"""Friedland F-033: reconstruct exact 2n×2n marked-core residual over GF(p).
The full all-n determinant theorem remains UNPROVED. No floating-point rank.
Usage: python verify_residual.py --max-n 17 --prime 1009
"""
import argparse
import numpy as np

def kernel(A,p):
    B=A.copy()%p
    nr,nc=B.shape
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    pivots=[];r=0
    for j in range(nc):
        if r==nr:break
        candidates=np.flatnonzero(B[r:,j])
        if len(candidates)==0:continue
        k=r+int(candidates[0])
        if k!=r:B[[r,k],:]=B[[k,r],:]
        B[r,j:]=B[r,j:]*inv[B[r,j]]%p
        coeff=B[:,j].copy();coeff[r]=0
        active=np.flatnonzero(coeff)
        B[active,j:]=(B[active,j:]-coeff[active,None]*B[r,j:])%p
        pivots.append(j);r+=1
    free=[j for j in range(nc) if j not in set(pivots)]
    N=np.zeros((nc,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        N[j,k]=1
        if pivots:N[pivots,k]=(-B[:len(pivots),j])%p
    assert np.array_equal((A@N)%p,np.zeros((nr,len(free)),dtype=np.int64))
    return r,N

def rank_square(A,p):
    r,N=kernel(A,p)
    return r

def determinant(A,p):
    B=A.copy()%p
    size=len(B);a=1
    for j in range(size):
        nz=next((k for k in range(j,size) if B[k,j]),None)
        if nz is None:return 0
        if nz!=j:B[[j,nz]]=B[[nz,j]];a=-a
        v=int(B[j,j]);a=a*v%p;iv=pow(v,-1,p)
        for i in range(j+1,size):
            mult=int(B[i,j])*iv%p
            if mult:B[i,j:]=(B[i,j:]-mult*B[j,j:])%p
    return a%p

def check(n,p):
    m=n+1;R=(n-2)*m
    normals=[];locations=[]
    for mark in range(n):
        cells=[(i,j) for j in range(m) for i in range(m)
               if i!=j and i!=mark and j!=mark]
        assert len(cells)==R+2
        A=np.array([[pow(x,i+m*j,p) for i,j in cells] for x in range(1,R+1)],
                   dtype=np.int64)
        r,N=kernel(A,p)
        assert r==R and N.shape==(R+2,2)
        normals.append(N)
        locations.append({cell:k for k,cell in enumerate(cells)})
    K=np.zeros((2*n,2*n),dtype=np.int64)
    for i in range(n):
        for mark in range(n):
            if mark==i:continue
            K[i,2*mark:2*mark+2]=normals[mark][locations[mark][(i,n)],:]
            K[n+i,2*mark:2*mark+2]=normals[mark][locations[mark][(n,i)],:]
    r=rank_square(K,p)
    assert r==2*n,(n,p,r)
    d=determinant(K,p)
    assert d!=0
    # Purely algebraic identity: K(gamma)=K(1)*diag(gamma_p I2)
    gamma=[i+1 for i in range(n)]
    KG=K.copy();factor=1
    for i,g in enumerate(gamma):
        KG[:,2*i:2*i+2]=KG[:,2*i:2*i+2]*g%p
        factor=factor*g*g%p
    assert determinant(KG,p)==d*factor%p
    print(f'F033_RESIDUAL_FULL n={n} p={p} original-cokernel=0 size={2*n}x{2*n} detmodp={d}',
          flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-n',type=int,default=17)
    parser.add_argument('--min-n',type=int,default=3)
    parser.add_argument('--prime',type=int,default=1009)
    args=parser.parse_args()
    for n in range(args.min_n,args.max_n+1):check(n,args.prime)
    print('FINITE_CHECKS_ONLY_UNIVERSAL_PROOF_OPEN',flush=True)
