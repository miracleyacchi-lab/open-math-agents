"""Exact prime-field certificate of the original Border(7,85,2,289,7).
No floating point rank, and no Lean acceptance claim.
The full matrix is reconstructed separately from the quotient calculation.
"""
import numpy as np

def reduce_arm(old_x,old_axis,new_axis,slope,p):
    a,d=new_axis.shape; b=len(old_x)
    R=(old_x.T[:,:,None]*old_axis[None,:,:]).transpose(0,2,1).reshape(a*d,b)%p
    D=np.repeat(slope,d)
    B=np.concatenate([(-D[:,None]*R)%p,R],axis=1)
    C=np.zeros((a*d,a*(a+4)),dtype=np.int64)
    for t in range(a):
        for i in range(a):
            C[i*d:(i+1)*d,t*(a+4)+i]=(slope[t]-slope[i])*new_axis[t]%p
        C[t*d:(t+1)*d,t*(a+4)+a]=(-slope[t]*new_axis[t])%p
        C[t*d:(t+1)*d,t*(a+4)+a+1]=new_axis[t]
    return B,C

def elim(B,C,p):
    M=np.concatenate([B,C],axis=1).astype(np.int16); r=0
    for c in range(B.shape[1]):
        nz=np.flatnonzero(M[r:,c])
        if not len(nz): continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]
        M[r,c:]=M[r,c:]*pow(int(M[r,c]),-1,p)%p
        v=M[r+1:,c].copy(); ids=np.flatnonzero(v)+r+1
        M[ids,c:]=(M[ids,c:]-v[ids-r-1,None]*M[r,c:])%p
        r+=1
    return r,M[r:,B.shape[1]:]

def trial(seed,p=11,d=85):
    a=7;b=289;rng=np.random.default_rng(seed)
    ox=rng.integers(p,size=(b,a));oy=rng.integers(p,size=(b,d));oz=rng.integers(p,size=(b,d));ny=rng.integers(p,size=(a,d));nz=rng.integers(p,size=(a,d));sy=np.arange(a);sz=rng.permutation(a)
    B,C=reduce_arm(ox,oz,nz,sy,p); l,L=elim(B,C,p)
    B,C=reduce_arm(ox,oy,ny,sz,p); C=C.reshape(a*d,a,a+4);C[:,:,[a,a+1,a+2,a+3]]=C[:,:,[a+2,a+3,a,a+1]].copy();rr,R=elim(B,C.reshape(a*d,-1),p)
    H=np.zeros((4*a,a*(a+4)),dtype=np.int64)
    for i in range(a):
      for j in range(2):
       for k in range(2):
        r=4*i+2*j+k
        for t in range(a):
          Y=(1,sy[t])[j]; Z=(1,sz[t])[k];c=t*(a+4)
          H[r,c+i]=Y*Z%p
          if t==i:
            H[r,c+a+j]=Z; H[r,c+a+2+k]=Y
    A=np.concatenate([L,R,H],axis=0)%p
    rank,_=elim(A,np.zeros((len(A),0),dtype=np.int64),p)
    return (l,rr,rank,2*a*d+l+rr+rank), (ox,oy,oz,ny,nz,sy,sz)

def actual_matrix(data,p=11):
    ox,oy,oz,ny,nz,sy,sz=data; b,a=ox.shape; d=oy.shape[1]; m=d+2
    Y=np.column_stack([np.ones(a,dtype=int),sy,ny]); Z=np.column_stack([np.ones(a,dtype=int),sz,nz]); X=np.eye(a,dtype=int)
    rows=[(i,j,k) for i in range(a) for j in range(m) for k in range(m) if j<2 or k<2]
    A=np.zeros((len(rows),a*(a+2*m)+4*b),dtype=np.int16)
    for r,(i,j,k) in enumerate(rows):
        for t in range(a):
            s=t*(a+2*m); A[r,s+i]=Y[t,j]*Z[t,k]%p; A[r,s+a+j]=X[t,i]*Z[t,k]%p; A[r,s+a+m+k]=X[t,i]*Y[t,j]%p
        s=a*(a+2*m)
        if j<2<=k: A[r,s+j::4]=ox[:,i]*oz[:,k-2]%p
        if k<2<=j: A[r,s+2+k::4]=ox[:,i]*oy[:,j-2]%p
    return A

if __name__=='__main__':
    res,data=trial(20261129)
    print("QUOTIENT_RANKS",res,flush=True)
    assert res==(578,578,62,2408)
    A=actual_matrix(data)
    rank,_=elim(A,np.zeros((len(A),0),dtype=np.int16),11)
    print("DIRECT_ORIGINAL_MATRIX",A.shape,rank,flush=True)
    assert A.shape==(2408,2423) and rank==2408
    print("BORDER_85_GF11_FULL_ROW_RANK_VERIFIED")
