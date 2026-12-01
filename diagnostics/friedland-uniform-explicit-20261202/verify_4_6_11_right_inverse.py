#!/usr/bin/env python3
"""Independent dense GF(3) right-inverse audit for literal 4x6x11 factors."""
import json
from pathlib import Path
import numpy as np
data=json.loads(Path(__file__).with_name('finite_4_6_11_gf3.json').read_text())
a,b,c=data['dims'];p=data['field'];r=data['r']
assert (a,b,c,p,r)==(4,6,11,3,14)
factors=[]
for X,Y,Z in data['factors']:
 factors.append(([(X//p**i)%p for i in range(a)],
                 [(Y//p**j)%p for j in range(b)],
                 [(Z//p**k)%p for k in range(c)]))
N=a*b*c;W=r*(a+b+c)
A=np.zeros((N,W),dtype=np.int64)
for t,(x,y,z) in enumerate(factors):
 off=t*(a+b+c)
 for i in range(a):
  for j in range(b):
   for k in range(c):
    row=(i*b+j)*c+k
    A[row,off+i]=y[j]*z[k]%p
    A[row,off+a+j]=x[i]*z[k]%p
    A[row,off+a+b+k]=x[i]*y[j]%p
T=np.concatenate((A,np.eye(N,dtype=np.int64)),axis=1)
rank=0;pivots=[]
for col in range(W):
 if rank==N:break
 found=np.flatnonzero(T[rank:,col])
 if found.size==0:continue
 idx=rank+int(found[0]);T[[rank,idx]]=T[[idx,rank]]
 T[rank]=T[rank]*pow(int(T[rank,col]),-1,p)%p
 other=np.flatnonzero(T[:,col]);other=other[other!=rank]
 if other.size:T[other]=(T[other]-T[other,col,None]*T[rank])%p
 pivots.append(col);rank+=1
assert rank==N
B=np.zeros((W,N),dtype=np.int64)
for i,k in enumerate(pivots):B[k]=T[i,W:]
assert np.array_equal((A@B)%p,np.eye(N,dtype=np.int64))
print(f'GF3_4_6_11_RIGHT_INVERSE_PASS rows={N} cols={W} rank={rank} checked={N*N}')
print('THIS IS A FINITE CERTIFICATE, NOT A GENERAL-N PROOF')
