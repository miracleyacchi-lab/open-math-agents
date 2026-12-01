#!/usr/bin/env python3
"""Finite seeds for arbitrary external-width marked-frame reduction.
All entries and rank operations are exact integers modulo the chosen prime.
A deterministic SHA-256 counter specifies the concrete dummy factors.
"""
import argparse
import hashlib
from itertools import product
import numpy as np
from numba import njit

@njit
def profile(A,p,inv,prefix):
    rows,cols=A.shape;r=0;pre=0
    for j in range(cols):
        if r==rows:
            if j<=prefix:pre=r
            break
        k=r
        while k<rows and A[k,j]==0:k+=1
        if k<rows:
            for l in range(j,cols):A[r,l],A[k,l]=A[k,l],A[r,l]
            v=inv[A[r,j]]
            for l in range(j,cols):A[r,l]=A[r,l]*v%p
            for i in range(r+1,rows):
                v=A[i,j]
                if v==0:continue
                for l in range(j,cols):A[i,l]=(A[i,l]-v*A[r,l])%p
            r+=1
        if j+1==prefix:pre=r
    return r,pre

def factors(kind,n,m,attempt,p,count):
    a=m if kind=='C' else n;b=m
    def entry(i):
        data=f'FRIEDLAND_MARK_SEED_V1:{kind}:{n}:{m}:{attempt}:{i}'.encode('ascii')
        return int.from_bytes(hashlib.sha256(data).digest()[:8],'big')%p
    arr=np.array([entry(i) for i in range(count*(a+b))],dtype=np.int64).reshape(count,a+b)
    return arr[:,:a],arr[:,a:]

def seed_matrix(kind,n,m,attempt,p):
    a=m if kind=='C' else n;b=m
    assert (a if kind=='C' else a+b)<p
    cells=[];vectors=[]
    for i,j in product(range(a),range(b)):
        if kind=='C' and i==j:continue
        ti=i+1;tj=j+1 if kind=='C' else a+j+1
        for k in range(2,n):
            beta=(pow(ti,k,p)-pow(tj,k,p))*pow(tj-ti,-1,p)%p
            alpha=(-pow(ti,k,p)-beta*ti)%p
            v=[0]*n;v[0]=alpha;v[1]=beta;v[k]=1
            assert sum(v[l]*pow(ti,l,p) for l in range(n))%p==0
            assert sum(v[l]*pow(tj,l,p) for l in range(n))%p==0
            cells.append((i,j));vectors.append(v)
    D=(n-2)*(m*(m-1) if kind=='C' else n*m)
    assert len(cells)==D
    if D==0:return np.zeros((0,0),dtype=np.int64)
    N=(D+n-1)//n;x,y=factors(kind,n,m,attempt,p,N)
    C=np.array(cells,dtype=np.int64);V=np.array(vectors,dtype=np.int64)
    # Rows are actual n-component evaluations at dummy products.
    return np.concatenate([(V*(xx[C[:,0]]*yy[C[:,1]])[:,None]).T%p for xx,yy in zip(x,y)],axis=0)

def check(kind,n,m,p):
    D=(n-2)*(m*(m-1) if kind=='C' else n*m);prefix=(D//n)*n
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    for attempt in range(1,21):
        M=seed_matrix(kind,n,m,attempt,p)
        r,pre=profile(np.ascontiguousarray(M.T),p,inv,prefix)
        if (r,pre)==(D,prefix):break
    else:raise AssertionError((kind,n,m,p,D,r,prefix,pre))
    # Canonical bytes: shape and little-endian signed 64-bit row-major entries.
    digest=hashlib.sha256(f'{M.shape[0]}x{M.shape[1]}:'.encode()+M.astype('<i8').tobytes(order='C')).hexdigest()
    print(f'SEED {kind} n={n} m={m} p={p} attempt={attempt} shape={M.shape[0]}x{M.shape[1]} rank={r} prefix={pre} sha256={digest}',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--min-n',type=int,default=2);ap.add_argument('--max-n',type=int,default=8);ap.add_argument('--prime',type=int,default=1009);o=ap.parse_args();count=0
    for n in range(o.min_n,o.max_n+1):
        for m in range(n,2*n):
            for kind in ['C','X']:
                check(kind,n,m,o.prime);count+=1
        print(f'ALL_MARK_COUNTS_AND_EXTERNAL_WIDTHS_REDUCED n={n}',flush=True)
    print(f'ALL_{count}_FINITE_SEEDS_PASS',flush=True)
