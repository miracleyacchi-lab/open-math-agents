"""Exact deterministic GF(101) reproduction of all square and gap seeds.
Run with Python and NumPy; no floating-point rank computation."""
import numpy as np
P=101

def rank(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    r=0
    for c in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,c])
        if not len(ix): continue
        s=r+ix[0]
        A[[r,s]]=A[[s,r]]
        A[r,c:]=A[r,c:]*pow(int(A[r,c]),-1,P)%P
        A[r+1:,c:]=(A[r+1:,c:]-A[r+1:,c,None]*A[r,c:])%P
        r+=1
        if r==A.shape[0]: break
    return r

def matrix(k,m,d,e,pairs):
    a,b=m+d,m+e
    A=np.eye(a,dtype=np.int64)
    B=np.eye(b,dtype=np.int64)
    C=np.eye(k,dtype=np.int64)
    Z=np.array([[pow(i+1,j,P) for j in range(k)] for i in range(m)],dtype=np.int64)
    def o(x,y,z): return np.einsum('i,j,l->ijl',x,y,z).ravel()
    cols=[]
    for i in range(m):
        cols += [o(x,B[i],Z[i]) for x in A]+[o(A[i],y,Z[i]) for y in B]+[o(A[i],B[i],z) for z in C]
    for x,y in pairs:
        cols.extend(o(x,y,z) for z in C)
    return np.array(cols,dtype=np.int64).T%P

def gap(k,m,q):
    x=m*(m-1)*(k-2)
    y=m*(k-1)*q
    return (x+k-1)//k+(y+k-1)//k>(x+y+k-1)//k

def main():
    ns=ng=0
    for k in range(2,8):
        for s in range(k):
            m=k+s
            n=(m*(m-1)*(k-2)+k-1)//k
            rng=np.random.default_rng(100000*k+100*s)
            pairs=[(rng.integers(0,P,m),rng.integers(0,P,m)) for _ in range(n)]
            A=matrix(k,m,0,0,pairs)
            assert rank(A)==A.shape[0],(k,s,A.shape)
            print('SQUARE_SEED',k,s,A.shape,flush=True)
            ns+=1
    for k in range(3,7):
        for s in range(2,k):
            m=k+s
            for q in range(1,k):
                if not gap(k,m,q):continue
                for d in range(q//2+1):
                    e=q-d;a=m+d;b=m+e
                    r=a*b-m*(a+b-2)//k
                    rng=np.random.default_rng(1000000*k+10000*s+1000*q+100*d)
                    pairs=[(rng.integers(0,P,a),rng.integers(0,P,b)) for _ in range(r-m)]
                    A=matrix(k,m,d,e,pairs)
                    assert rank(A)==A.shape[0],(k,s,d,e,A.shape)
                    print('COMBINED_SEED',k,s,d,e,A.shape,flush=True)
                    ng+=1
    assert ns==27 and ng==37,(ns,ng)
    print('ALL_SEEDS_PASSED',ns,ng)
if __name__=='__main__':main()
