"""GF(101) audit for m = 0 or 1 (mod k) marked k-plane theorem."""
import numpy as np
from friedland_uniform_k_plus_one import rank, inner, arms
P=101

def cross_routes(k,q):
    assert k>=2 and q in (k,k+1)
    missing=[(j%k,(j+1)%k) if j<k else (0,1) for j in range(q)]
    split=[k-2]*k if q==k else [max(0,k-2-max(0,j-1)) for j in range(k)]+[0]
    cx={}; cy={}; rec={}
    for j,(u,v) in enumerate(missing):
        src=[i for i in range(k) if i not in (u,v)]
        n=split[j]; assert 0<=n<=k-2
        rec[u,j]=n;rec[v,j]=k-2-n
        for t,i in enumerate(src):cx[i,j]=u if t<n else v
    for i in range(k):
        src=[j for j in range(q) if i not in missing[j]]
        dst=[j for j in range(q) if i in missing[j] for _ in range(k-2-rec[i,j])]
        assert len(src)==len(dst),(k,q,i,src,dst)
        cy.update({(i,j):t for j,t in zip(src,dst)})
    assert cx.keys()==cy.keys()
    return [(i,j,cx[i,j],cy[i,j]) for i,j in cx]

def groups(k,m):
    assert m>=k and m%k in (0,1)
    return [list(range(i*k,(i+1)*k+(1 if i==m//k-1 else 0)* (m%k))) for i in range(m//k)]

def samples(k,m,d,e,eps):
    a,b=m+d,m+e; A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64)
    G=groups(k,m); pairs=[]
    def emb(v,ind,E): return v@E[ind]
    for g in G:
        if len(g)==k:
            pairs.extend((A[g[i]]+eps*A[g[0]],B[g[j]]+eps*B[g[0]]) for i in range(1,k) for j in range(1,k) if i!=j)
        else:pairs.extend((emb(x,g,A),emb(y,g,B)) for x,y in inner(k,eps))
    for n,g in enumerate(G):
        for h in G[n+1:]:
            for i,j,u,v in cross_routes(k,len(h)):
                pairs.append((A[g[i]]+eps*A[g[u]],B[h[j]]+eps*B[h[v]]))
                pairs.append((A[h[j]]+eps*A[h[v]],B[g[i]]+eps*B[g[u]]))
    pairs.extend((A[i],B[j]) for i in range(m,a) for j in range(m,b))
    ext=[(0,i) for i in range(m,a)]+[(1,j) for j in range(m,b)]
    def arm(g,v,p,labels):
        x=emb(v,g,A);y=emb(v,g,B)
        for coeff,(axis,i) in zip(p,labels):
            if axis==0:x[i]=coeff
            else:y[i]=coeff
        pairs.append((x,y))
    for g in G:
        if len(g)==k:
            E=np.eye(k,dtype=np.int64)
            for label in ext:
                for i in range(1,k):arm(g,E[i]+eps*E[0],[1],[label])
        else:
            for off in range(0,len(ext),k):
                labels=ext[off:off+k];q=len(labels)
                for x,y,p in arms(k,q,eps):
                    assert np.array_equal(x,y);arm(g,x,p,labels)
    r=a*b-(m*(a+b-2))//k
    assert len(pairs)+m==r,(k,m,d,e,len(pairs)+m,r)
    return pairs

def local(k,m,d,e,eps):
    a,b=m+d,m+e; A=np.eye(a,dtype=np.int64); B=np.eye(b,dtype=np.int64); C=np.eye(k,dtype=np.int64)
    Z=np.array([[pow(i,j,P) for j in range(k)] for i in range(m)],dtype=np.int64)
    def outer(x,y,z):return np.einsum('i,j,l->ijl',x,y,z).ravel()
    cols=[]
    for i in range(m):cols += [outer(x,B[i],Z[i]) for x in A]+[outer(A[i],y,Z[i]) for y in B]+[outer(A[i],B[i],z) for z in C]
    for x,y in samples(k,m,d,e,eps):cols.extend(outer(x,y,z) for z in C)
    return np.array(cols,dtype=np.int64).T

def main():
    for k in range(2,101):
        for q in (k,k+1):cross_routes(k,q)
    print('CROSS_ROUTE_COUNTS_ACCEPTED 198',flush=True)
    for k,m in [(2,4),(2,5),(3,6),(3,7),(3,9),(3,10),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13)]:
        for d,e in [(0,0),(1,2),(0,k)]:
            for eps in range(1,12):
                M=local(k,m,d,e,eps); rr=rank(M)
                if rr==M.shape[0]:break
            assert rr==M.shape[0],(k,m,d,e,rr,M.shape)
            print(f'ORIGINAL_LOCAL k={k} m={m} a={m+d} b={m+e} r={(m+d)*(m+e)-m*(2*m+d+e-2)//k} rank={rr} cols={M.shape[1]} eps={eps}',flush=True)
    for t in range(4,10001,2):
        a,b,c,r=7,1+3*t,6*t-3,14*t-7
        assert a<=b<=c<=(a-1)*(b-1) and r<(a-1)*(b-1)
        assert a*b*c==r*(a+b+c-2) and r==7*(c//3)
        assert 5*(c-1)//2>r and 2*(a*c-r)>a*(a+c-2) and 2*(b*c-r)>b*(b+c-2)
    print('FAMILY_ARITHMETIC_ACCEPTED 4999',flush=True)
    print('ALL_EXACT_GF101_CHECKS_PASSED',flush=True)
if __name__=='__main__':main()
