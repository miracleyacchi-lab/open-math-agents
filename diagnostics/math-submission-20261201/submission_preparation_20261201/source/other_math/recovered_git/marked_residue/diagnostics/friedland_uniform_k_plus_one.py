"""Exact GF(101) audit of the (k+1)-mark local tangent construction."""
import numpy as np
P=101

def rank(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    n,m=A.shape; q=0
    for j in range(m):
        ids=np.flatnonzero(A[q:,j])
        if not len(ids): continue
        i=q+int(ids[0]); A[[q,i]]=A[[i,q]]
        A[q,j:]=A[q,j:]*pow(int(A[q,j]),-1,P)%P
        for s in range(q+1,n,128):
            t=min(s+128,n)
            A[s:t,j:]=(A[s:t,j:]-A[s:t,j:j+1]*A[q:q+1,j:])%P
        q+=1
        if q==n: break
    return q

def marked(k):
    return np.vstack([np.eye(k,dtype=np.int64),np.ones((1,k),dtype=np.int64)])

def inner(k,eps):
    m=k+1; E=np.eye(m,dtype=np.int64)
    return [(E[i]+eps*E[(j-1)%m],E[j]+eps*E[(i+2)%m])
            for i in range(m) for j in range(m)
            if j not in (i,(i+1)%m,(i+2)%m)]

def arms(k,q,eps):
    m=k+1; E=np.eye(m,dtype=np.int64); D=np.eye(q,dtype=np.int64)
    if q==k:
        out=[]
        for i in range(m):
            for ell in range(1,k):
                p=D[1]-(i+1)*D[0]
                if ell>1: p=p+D[ell]
                v=E[i]+eps*E[(i+ell)%m]
                out.append((v,v,p))
        return out
    return [(E[i]+eps*E[0],E[i]+eps*E[0],D[ell])
            for i in range(1,m) for ell in range(q)]

def inner_matrix(k,eps):
    m=k+1; E=np.eye(k,dtype=np.int64)
    def basis(i,j):
        if max(i,j)<k: return E[[l for l in range(k) if l not in (i,j)]]
        inds=[l for l in range(k) if l!=min(i,j)]
        return np.array([E[l]-E[inds[0]] for l in inds[1:]],dtype=np.int64).reshape(k-2,k)
    entries=[(i,j,basis(i,j)) for i in range(m) for j in range(m) if i!=j]
    rows=[np.concatenate([x[i]*y[j]*B.T for i,j,B in entries],axis=1) for x,y in inner(k,eps)]
    n=m*(m-1)*(k-2)
    return np.concatenate(rows,axis=0) if rows else np.zeros((0,n),dtype=np.int64)

def arm_matrix(k,q,eps):
    m=k+1; E=np.eye(k,dtype=np.int64)
    bases=[np.delete(E,i,axis=0) for i in range(k)]+[E[1:]-E[0]]
    return np.concatenate([np.concatenate([p[l]*x[i]*bases[i].T for i in range(m) for l in range(q)],axis=1)
                           for x,y,p in arms(k,q,eps)],axis=0)

def choose(make,n):
    for eps in range(1,P):
        if rank(make(eps))==n: return eps
    raise AssertionError(('no full rank',n))

def factors(k,d,e,ei,ea):
    m=k+1; a=m+d; b=m+e
    def pad(v,n): return np.pad(v,(0,n-len(v)))
    samples=[(pad(x,a),pad(y,b)) for x,y in inner(k,ei)]
    A=np.eye(a,dtype=np.int64); B=np.eye(b,dtype=np.int64)
    samples += [(A[i],B[j]) for i in range(m,a) for j in range(m,b)]
    labels=[(0,i) for i in range(m,a)]+[(1,j) for j in range(m,b)]
    for start in range(0,len(labels),k):
        block=labels[start:start+k]; q=len(block)
        for x,y,p in arms(k,q,ea[q]):
            xx=pad(x,a); yy=pad(y,b)
            for coeff,(axis,index) in zip(p,block):
                if axis==0: xx[index]=coeff
                else: yy[index]=coeff
            samples.append((xx,yy))
    r=a*b-(m*(a+b-2))//k
    assert len(samples)+m==r,(k,d,e,len(samples)+m,r)
    return samples

def local_matrix(k,d,e,ei,ea):
    m=k+1; a=m+d; b=m+e
    A=np.eye(a,dtype=np.int64); B=np.eye(b,dtype=np.int64); C=np.eye(k,dtype=np.int64)
    def outer(x,y,z): return np.einsum('i,j,l->ijl',x,y,z).ravel()
    cols=[]
    for i,z in enumerate(marked(k)):
        cols += [outer(x,B[i],z) for x in A]+[outer(A[i],y,z) for y in B]+[outer(A[i],B[i],w) for w in C]
    for x,y in factors(k,d,e,ei,ea): cols += [outer(x,y,w) for w in C]
    return np.array(cols,dtype=np.int64).T

def main():
    for k in range(2,10):
        m=k+1; n=m*(m-1)*(k-2)
        ei=choose(lambda eps:inner_matrix(k,eps),n)
        ea={q:choose(lambda eps:arm_matrix(k,q,eps),m*q*(k-1)) for q in range(1,k+1)}
        print(f'k={k} inner={n} eps={ei} arms={[(q,m*q*(k-1),ea[q]) for q in ea]}',flush=True)
        if k<=6:
            for d,e in [(0,0),(1,0),(0,k),(1,k-1),(k//2,k//2+2)]:
                M=local_matrix(k,d,e,ei,ea); actual=rank(M)
                assert actual==M.shape[0],(k,d,e,M.shape,actual)
                print(f'  ORIGINAL_LOCAL a={m+d} b={m+e} k={k} rank={actual} cols={M.shape[1]}',flush=True)
    print('ALL_EXACT_GF101_CHECKS_PASSED',flush=True)
if __name__=='__main__': main()

def global_audit(t):
    k=4; m=5; a=5; b=4*t+1; c=12*t; r=15*t; h=c//k
    rng=np.random.default_rng(20261130+t)
    def outer(x,y,z): return np.einsum('i,j,l->ijl',x,y,z).ravel()
    A=np.eye(a,dtype=np.int64); B=np.eye(b,dtype=np.int64); C=np.eye(k,dtype=np.int64)
    for attempt in range(1,101):
        X=rng.integers(0,P,(r,a)); Y=rng.integers(0,P,(r,b)); Z=rng.integers(0,P,(r,k))
        ranks=[]
        for g in range(h):
            cols=[outer(x,y,w) for x,y in zip(X,Y) for w in C]
            for i in range(g*m,(g+1)*m):
                cols += [outer(u,Y[i],Z[i]) for u in A]+[outer(X[i],v,Z[i]) for v in B]
            ranks.append(rank(np.array(cols).T))
        if min(ranks)==a*b*k:
            print(f'GLOBAL_COMMON a={a} b={b} c={c} r={r} blocks={h} ranks={ranks} attempt={attempt}',flush=True)
            return
    raise AssertionError(('global audit failed',t))

if __name__=='__main__':
    for t in (1,3,6): global_audit(t)
