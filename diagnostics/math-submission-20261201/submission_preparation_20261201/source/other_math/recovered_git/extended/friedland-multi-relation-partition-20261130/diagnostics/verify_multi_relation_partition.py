"""Exact local tangent certificate checker for multi-relation partitions.
Requires NumPy. No numerical rank or floating point operations are used.
"""
import json
import numpy as np
P=101
CASES=[(6,7,19,27),(7,8,27,38),(7,8,25,37),(7,9,32,44),(8,8,33,45),(8,9,41,53),(8,9,36,51),(9,9,42,59),(7,9,28,42),(7,9,30,43),(7,9,35,45),(7,9,37,46),(7,9,41,47),(7,9,44,48),(7,9,47,49)]

def partition(a,b,c,r):
    s=a+b-2; d=a*b-r
    for cap in range(1,c+1):
        dp=[(0,[])]+[(10**9,[]) for _ in range(c)]
        for i in range(1,c+1):
            dp[i]=min((dp[i-m][0]+(d*m+s-1)//s,dp[i-m][1]+[m]) for m in range(1,min(i,cap)+1))
        n,ms=dp[c]
        if n<=r:
            ns=[(d*m+s-1)//s for m in ms]
            ns[0]+=r-n
            return list(zip(ns,ms))
    raise ValueError('no partition')

def matrix(x,y,z,start,n):
    r,a=x.shape; b=y.shape[1]; m=z.shape[1]
    w=np.einsum('ti,tj,kl->ijktl',x,y,np.eye(m,dtype=np.int32)).reshape(a*b*m,r*m)
    xs=x[start:start+n]; ys=y[start:start+n]
    u=np.einsum('il,tj,tk->ijktl',np.eye(a,dtype=np.int32),ys,z).reshape(a*b*m,n*a)
    v=np.einsum('ti,jl,tk->ijktl',xs,np.eye(b,dtype=np.int32),z).reshape(a*b*m,n*b)
    return np.concatenate([w,u,v],axis=1)%P

def rank_mod(A):
    A=A.copy(); h,w=A.shape; k=0
    for j in range(w):
        hits=np.flatnonzero(A[k:,j])
        if not len(hits): continue
        i=k+int(hits[0]); A[[i,k]]=A[[k,i]]
        A[k,j:]=(A[k,j:]*pow(int(A[k,j]),-1,P))%P
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j:j+1]*A[k:k+1,j:])%P
        k+=1
        if k==h: break
    return k

def certify(case):
    a,b,c,r=case; groups=partition(*case)
    assert (a*b*c+a+b+c-3)//(a+b+c-2)==r
    for seed in range(1,11):
        rng=np.random.default_rng(seed)
        x=rng.integers(0,P,size=(r,a),dtype=np.int32); y=rng.integers(0,P,size=(r,b),dtype=np.int32)
        start=0; cert=[]
        for n,m in groups:
            z=rng.integers(0,P,size=(n,m),dtype=np.int32)
            A=matrix(x,y,z,start,n); rk=rank_mod(A)
            if rk!=a*b*m: break
            cert.append(dict(n=n,m=m,z=z.tolist(),rows=A.shape[0],cols=A.shape[1],rank=rk)); start+=n
        if len(cert)==len(groups):
            assert start==r and sum(g['m'] for g in cert)==c
            return dict(case=case,seed=seed,x=x.tolist(),y=y.tolist(),groups=cert)
    raise RuntimeError((case,groups,rk))

def verify(cert):
    a,b,c,r=cert['case']; x=np.array(cert['x'],dtype=np.int32); y=np.array(cert['y'],dtype=np.int32)
    assert x.shape==(r,a) and y.shape==(r,b)
    start=0; width=0
    for g in cert['groups']:
        n,m=g['n'],g['m']; z=np.array(g['z'],dtype=np.int32)
        assert z.shape==(n,m)
        A=matrix(x,y,z,start,n); assert rank_mod(A)==a*b*m
        start+=n; width+=m
    assert start==r and width==c

if __name__=='__main__':
    import sys
    if len(sys.argv)>1:
        for cert in json.load(open(sys.argv[1])): verify(cert); print('VERIFIED',cert['case'])
    else:
        certs=[]
        for case in CASES:
            cert=certify(case); certs.append(cert)
            print(case,'seed',cert['seed'],'blocks',[(g['n'],g['m'],g['rank'],g['cols']) for g in cert['groups']],flush=True)
        with open('friedland_multi_relation_certificates.json','w') as f: json.dump(certs,f,separators=(',',':'))
