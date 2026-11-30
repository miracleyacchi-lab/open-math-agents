import numpy as np
import json
P=101

def mat(x,y,z,active):
    r,a=x.shape; b=y.shape[1]; c=z.shape[1]
    w=np.einsum('ti,tj,kl->ijktl',x,y,np.eye(c,dtype=np.int32)).reshape(a*b*c,r*c)
    u=np.einsum('il,tj,tk->ijktl',np.eye(a,dtype=np.int32),y[active],z[active]).reshape(a*b*c,len(active)*a)
    v=np.einsum('ti,jl,tk->ijktl',x[active],np.eye(b,dtype=np.int32),z[active]).reshape(a*b*c,len(active)*b)
    return np.concatenate([w,u,v],axis=1)%P

def rank(A):
    A=A.copy(); k=0; piv=[]
    for j in range(A.shape[1]):
        hits=np.flatnonzero(A[k:,j])
        if not len(hits): continue
        i=k+int(hits[0]); A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,P)%P
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j:j+1]*A[k:k+1,j:])%P
        k+=1; piv.append(j)
        if k==len(A):break
    return k,piv

def witness(a,b,c,r,n):
    for seed in range(1,21):
        rng=np.random.default_rng(seed)
        x,y,z=[rng.integers(0,P,size=(r,d),dtype=np.int32) for d in (a,b,c)]
        A=mat(x,y,z,np.arange(n)); k,piv=rank(A)
        if k==len(A):
            return dict(a=a,b=b,c=c,r=r,n=n,seed=seed,rows=k,cols=A.shape[1],x=x.tolist(),y=y.tolist(),z=z.tolist(),pivots=piv)
    raise RuntimeError((a,b,c,r,n,k))

def pencil(u,v,w,r):
    m=max(2,(2*(u*v-r)+u+v-3)//(u+v-2))
    return w%2==0 and m<=min(u,v,r) and w//2*m<=r

def mixed(u,v,w,r):
    m=max(2,(2*(u*v-r)+u+v-3)//(u+v-2))
    n=next((i for i in range(min(u,v,r)+1) if (u-i)*(v-i)<=r-i),r+1)
    return w%2==1 and m<=min(u,v,r) and n<=min(u,v,r) and w//2*m+n<=r

def count(a,b,c):return (a*b*c+a+b+c-3)//(a+b+c-2)

def residual_h3():
    out=[]
    for b in range(6,16):
        if b%3==0:continue
        r=2*b-3;c=min(2*(b-1),r*(b+1)//(b+3))
        if not(b<c and c!=b+2 and count(3,b,c)==r and (b<9 or c in (2*b-6,2*b-5))):continue
        if any(pencil(*t,r) for t in [(3,b,c),(b,c,3),(3,c,b)]):continue
        if c<=r and r+1<=(r-c+2)*(b//3)+(r-c):continue
        out.append((3,b,c,r))
    return out

def main():
    certs=[]
    for a,b in [(5,7),(5,13),(7,11),(11,13),(13,17),(17,19)]:
        h,rem=divmod((2*a-3)*b-3*a+2,6);assert rem==0
        c=2*h+1;r=3*h+2
        assert count(a,b,c)==r and c==r*(a+b-2)//(a*b-r)
        assert (a-2)*(b-2)<=r-2 and 2*(a*b-r)==3*(a+b-2)
        assert not any(pencil(*t,r) for t in [(a,b,c),(b,c,a),(a,c,b)])
        for n,m in [(3,2),(2,1)]:
            q=witness(a,b,m,r,n);certs.append(q); print('MIXED',a,b,c,r,n,m,q['rows'],q['cols'],q['seed'],flush=True)
    for a,b,c,r in residual_h3():
        q=witness(a,b,c,r,r);certs.append(q);print('H2 h=3',a,b,c,r,q['rows'],q['cols'],q['seed'],flush=True)
    total=hits=0
    for a in range(4,13):
        for b in range(a,61):
            for r in range(1,(a-1)*(b-1)):
                c=min((a-1)*(b-1),r*(a+b-2)//(a*b-r))
                if c<b or count(a,b,c)!=r:continue
                ts=[(a,b,c),(b,c,a),(a,c,b)]
                if any(pencil(*t,r) for t in ts):continue
                total+=1;hits+=int(any(mixed(*t,r) for t in ts))
    print('R3 H3 residual scan',total,hits,flush=True)
    with open('friedland_mixed_pencil_certificates.json','w') as f:json.dump(certs,f,separators=(',',':'))

if __name__=='__main__':main()
