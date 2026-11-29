"""Exact modular audit of block-supported width-two borders.
Numerical certificates are not Lean proofs. Seed and NumPy version pinned.
"""
import numpy as np
from pathlib import Path
import json
CASES={(7,10):([5,5],[14,14]),(7,28):([4]*7,[13]*6+[12]),(8,33):([3]*11,[11]*11),(8,34):([3]*10+[4],[11]*10+[15])}
P=11
SEED=20261129
def critical(a,m):
    return (a*m*m+a+2*m-3)//(a+2*m-2)
def rank(A,p=P):
    V=A.copy()%p; n,m=V.shape; r=0
    for c in range(m):
        ids=np.flatnonzero(V[r:,c])
        if not len(ids): continue
        k=r+ids[0]; V[[r,k]]=V[[k,r]]
        V[r,c:]=V[r,c:]*pow(int(V[r,c]),-1,p)%p
        ids=np.flatnonzero(V[r+1:,c])+r+1
        V[ids,c:]=(V[ids,c:]-V[ids,c,None]*V[r,c:])%p
        r+=1
        if r==n: break
    return r
def factors(a,m,seed=SEED):
    sizes,counts=CASES[a,m]; r=critical(a,m)
    assert sum(sizes)==m and sum(counts)==r
    rng=np.random.default_rng(seed)
    X=rng.integers(P,size=(r,a)); Y=np.zeros((r,m),dtype=np.int64); Z=Y.copy()
    t=k=0
    for b,c in zip(sizes,counts):
        Y[t:t+c,k:k+b]=rng.integers(P,size=(c,b)); Z[t:t+c,k:k+b]=rng.integers(P,size=(c,b))
        t+=c;k+=b
    sy=np.arange(a); sz=rng.permutation(a)
    U=np.eye(a,dtype=np.int64)
    V=np.column_stack([np.ones(a,dtype=np.int64),sy,rng.integers(P,size=(a,m))])
    W=np.column_stack([np.ones(a,dtype=np.int64),sz,rng.integers(P,size=(a,m))])
    return X,Y,Z,U,V,W
def boundary(a,m,f):
    X,Y,Z,U,V,W=f; d=m+2; r=len(X); stride=a+2*d
    rows=[(i,j,k) for i in range(a) for j in range(d) for k in range(d) if j<2 or k<2]
    A=np.zeros((len(rows),a*stride+4*r),dtype=np.int64)
    for q,(i,j,k) in enumerate(rows):
        for t in range(a):
            s=t*stride
            A[q,s+i]=V[t,j]*W[t,k]; A[q,s+a+j]=U[t,i]*W[t,k]; A[q,s+a+d+k]=U[t,i]*V[t,j]
        s=a*stride
        if j<2<=k: A[q,s+j::4]=X[:,i]*Z[:,k-2]
        if k<2<=j: A[q,s+2+k::4]=X[:,i]*Y[:,j-2]
    return A%P
def row_reduce(B,E):
    """Store the exact row transformation, check its invertibility and action."""
    B=B.copy()%P; E=E.copy()%P; original=B.copy(); origE=E.copy()
    R=np.eye(len(B),dtype=np.int64); z=0; piv=[]
    for c in range(B.shape[1]):
        k=next((k for k in range(z,B.shape[0]) if B[k,c]),None)
        if k is None: continue
        B[[z,k]]=B[[k,z]]; E[[z,k]]=E[[k,z]]; R[[z,k]]=R[[k,z]]
        v=pow(int(B[z,c]),-1,P); B[z]=B[z]*v%P; E[z]=E[z]*v%P; R[z]=R[z]*v%P
        mult=B[:,c].copy(); mult[z]=0
        B=(B-mult[:,None]*B[z])%P; E=(E-mult[:,None]*E[z])%P; R=(R-mult[:,None]*R[z])%P
        piv.append(c); z+=1
    assert rank(R)==len(R)
    assert np.array_equal(R@original%P,B) and np.array_equal(R@origE%P,E)
    assert np.array_equal(B[:z,piv],np.eye(z,dtype=int)) and not B[z:].any()
    return R,piv,E[z:]
def quotient(a,m,f,A):
    X,Y,Z,U,V,W=f; d=m+2; stride=a+2*d
    rows=[(i,j,k) for i in range(a) for j in range(d) for k in range(d) if j<2 or k<2]
    ix={r:k for k,r in enumerate(rows)}
    shared=[t*stride+c for t in range(a) for c in [*range(a),a,a+1,a+d,a+d+1]]
    center=[ix[i,j,k] for i in range(a) for j in range(2) for k in range(2)]
    outside=[c for c in range(A.shape[1]) if c not in shared]
    assert not A[np.ix_(center,outside)].any()
    residual=[A[np.ix_(center,shared)]]; local=[]; bstart=tstart=0
    for b,n in zip(*CASES[a,m]):
        for arm in (0,1):
            r0=[ix[i,0,k+2] if arm==0 else ix[i,k+2,0] for i in range(a) for k in range(bstart,bstart+b)]
            r1=[ix[i,1,k+2] if arm==0 else ix[i,k+2,1] for i in range(a) for k in range(bstart,bstart+b)]
            slopes=np.repeat(V[:,1] if arm==0 else W[:,1],b)
            old=[a*stride+4*t+2*arm+j for t in range(tstart,tstart+n) for j in range(2)]
            long=[i*stride+(a+d if arm==0 else a)+k+2 for i in range(a) for k in range(bstart,bstart+b)]
            assert np.array_equal(A[np.ix_(r0,long)],np.eye(a*b,dtype=int))
            assert np.array_equal(A[np.ix_(r1,long)],np.diag(slopes))
            Q=(A[r1]-slopes[:,None]*A[r0])%P
            other=[j for j in range(A.shape[1]) if j not in shared and j not in old]
            assert not Q[:,other].any()
            R,piv,E=row_reduce(Q[:,old],Q[:,shared])
            residual.append(E)
            local.append(dict(arm=arm,width=b,old_terms=n,pivots=piv,transform=R.tolist()))
        bstart+=b;tstart+=n
    R=np.concatenate(residual)
    I=np.eye(len(R),dtype=np.int64)
    T,piv,E=row_reduce(R,I)
    assert len(piv)==len(R)
    B=np.zeros((R.shape[1],len(R)),dtype=np.int64); B[piv]=T
    assert np.array_equal(R@B%P,I)
    return local,R,B
def main():
    records=[]
    for a,m in CASES:
        f=factors(a,m); A=boundary(a,m,f)
        k=rank(A); assert k==len(A)
        blocks,R,B=quotient(a,m,f,A)
        print(f'STRUCTURED_BORDER a={a} m={m} seed={SEED} rows={A.shape[0]} cols={A.shape[1]} rank={k} local_blocks={len(blocks)} residual={R.shape[0]}x{R.shape[1]} residual_rank={len(R)}',flush=True)
        records.append(dict(a=a,m=m,p=P,seed=SEED,factors=[v.tolist() for v in f],blocks=blocks,residual=R.tolist(),right_inverse=B.tolist()))
    Path('structured_border_certificates.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
if __name__=='__main__': main()
