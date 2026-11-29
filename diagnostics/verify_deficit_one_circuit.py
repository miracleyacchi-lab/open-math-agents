import numpy as np
P=10007

def rank(M):
    M=np.asarray(M,dtype=np.int64).copy()%P
    n,m=M.shape;r=0
    for j in range(m):
        if r==n: break
        cand=np.flatnonzero(M[r:,j])
        if not len(cand): continue
        k=r+int(cand[0]);M[[r,k]]=M[[k,r]]
        M[r]=M[r]*pow(int(M[r,j]),-1,P)%P
        M[r+1:]=(M[r+1:]-M[r+1:,j,None]*M[r])%P
        r+=1
    return r

def verify(p,q):
    a,b=p+1,q+1; r=p*q; s=p+q
    alpha=np.array([[pow(j+2,i+1,P) for j in range(q)] for i in range(p)])
    beta=np.array([[pow(i+2,j+1,P) for j in range(q)] for i in range(p)])
    assert all(len(set(row))==q for row in alpha)
    assert all(len(set(col))==p for col in beta.T)
    def factors(i,j):
        x=np.zeros(a,dtype=np.int64); y=np.zeros(b,dtype=np.int64)
        x[0]=alpha[i,j];x[i+1]=1;y[0]=beta[i,j];y[j+1]=1
        return x,y
    def Q(M):
        D=M[1:,1:]
        return np.r_[M[0,0]-(D*alpha*beta).sum(), M[0,1:]-(D*alpha).sum(axis=0), M[1:,0]-(D*beta).sum(axis=1)]%P
    pts=[(i,j) for i in range(p) for j in range(q)]
    assert all(not Q(np.outer(*factors(i,j))).any() for i,j in pts)
    star=[(0,j) for j in range(min(q,p+1))]+[(i,0) for i in range(1,p)]
    n=len(star); norms=np.array([np.r_[1,-beta[i],-alpha[:,j]] for i,j in star])
    assert rank(norms)==n
    cols=[]
    for t,(i,j) in enumerate(star):
        x,y=factors(i,j); z=np.ones(n-1,dtype=np.int64) if t==n-1 else np.eye(n-1,dtype=np.int64)[t]
        tang=[Q(np.outer(v,y)) for v in np.eye(a,dtype=np.int64)]+[Q(np.outer(x,v)) for v in np.eye(b,dtype=np.int64)]
        assert rank(np.array(tang).T)==s
        assert not (np.array(tang)@norms[t]%P).any()
        cols += [np.outer(z,v).ravel() for v in tang]
    M=np.array(cols).T
    rr=rank(M); assert rr==(s+1)*(n-1)
    print(f'p={p} q={q} n={n} group_rank={rr}/{M.shape[0]} columns={M.shape[1]}')

def full_test(p,q,c):
    a,b,r=p+1,q+1,p*q
    g=r-c; L=p+min(q,p+1)-1
    assert 1<=g<=r<=g*L
    sizes=[r//g+int(i<r%g) for i in range(g)]
    z=np.zeros((r,c),dtype=np.int64); t=k=0
    for n in sizes:
        z[t:t+n-1,k:k+n-1]=np.eye(n-1,dtype=np.int64)
        z[t+n-1,k:k+n-1]=1
        t+=n;k+=n-1
    rng=np.random.default_rng(20261129+p*100+q)
    x=rng.integers(0,P,size=(r,a),dtype=np.int64)
    y=rng.integers(0,P,size=(r,b),dtype=np.int64)
    cols=[]
    for i in range(r):
        cols.extend(np.einsum('i,j,k->ijk',v,y[i],z[i]).ravel() for v in np.eye(a,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x[i],v,z[i]).ravel() for v in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x[i],y[i],v).ravel() for v in np.eye(c,dtype=np.int64))
    M=np.array(cols).T
    rr=rank(M); assert rr==a*b*c
    print(f'FULL_TANGENT {a}x{b}x{c} r={r} rank={rr}/{M.shape[0]} columns={M.shape[1]}')

if __name__=='__main__':
    for p,q in [(2,2),(2,3),(3,3),(3,4),(3,6),(4,4),(4,5),(5,5),(5,6),(5,8),(6,6),(7,7)]:
        verify(p,q)
    for p in range(2,1001):
        for q in (p,p+1):
            r=p*q;s=p+q;L=p+min(q,p+1)-1
            cm=r-(r+L-1)//L
            ctop=r*s//(s+1)
            assert ctop-cm == (p%2==0)
    print('ARITHMETIC_1998_CASES_OK')
    for p,q,c in [(3,3,7),(3,4,10),(4,4,13),(5,5,22),(5,6,27)]:
        full_test(p,q,c)
