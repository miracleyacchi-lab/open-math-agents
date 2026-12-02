"""Exact original derivative checks for 3-slice m=a+1 construction.
Python 3, numpy, numba. No numerical rank or floating point operations.
"""
import numpy as np
from numba import njit
from math import gcd
from itertools import product

SPECIAL={3:([(0,1,2,2),(1,0,2,2),(1,3,4,2)],(2,4)),
4:([(0,1,2,2),(3,0,1,1),(1,3,4,0),(2,4,0,3),(2,5,3,1),(3,2,5,1)],None),
5:([(0,1,2,2),(0,3,4,1),(2,0,3,1),(4,0,3,3),(3,1,2,4),(1,2,4,4),(2,4,5,3),(1,6,5,2),(3,5,6,4)],(4,6))}
# Each tile (i,j,k,l) has anchor (i,j), horizontal (i,k), vertical (l,j).
def rectangle(rows,cols):
    if len(rows)!=3:
        assert len(cols)==3
        return [(j,i,l,k) for i,j,k,l in rectangle(cols,rows)]
    if len(cols)==3:
        return [(rows[i],cols[i],cols[(i+1)%3],rows[(i+1)%3]) for i in range(3)]
    if len(cols)==2:
        return [(rows[0],cols[0],cols[1],rows[1]),(rows[2],cols[1],cols[0],rows[1])]
    if len(cols)==4:return rectangle(rows,cols[:2])+rectangle(rows,cols[2:])
    if len(cols)==5:return rectangle(rows,cols[:3])+rectangle(rows,cols[3:])
    raise ValueError((rows,cols))
def core(A):
    M=3+A%3; groups=[list(range(M))]+[list(range(i,i+3)) for i in range(M,A,3)]
    spec,rest=SPECIAL[M]; cols=list(range(M))+[A,A+1]
    tiles=[(i,cols[j],cols[k],l) for i,j,k,l in spec]
    if rest is not None:rest=(rest[0],cols[rest[1]])
    for i,rows in enumerate(groups):
        for j,columns in enumerate(groups):
            if i==j==0:continue
            if i==j:
                u,v,w=rows;tiles.extend([(u,v,w,w),(v,u,w,w)])
            else:tiles.extend(rectangle(rows,columns))
        if i!=0:tiles.extend(rectangle(rows,[A,A+1]))
    cells=[p for i,j,k,l in tiles for p in [(i,j),(i,k),(l,j)]]+([] if rest is None else [rest])
    expected={(i,j) for i in range(A) for j in range(A+2) if i!=j and not(i==0 and j>=A)}
    assert len(cells)==len(set(cells)) and set(cells)==expected
    return tiles,rest

def construct(a,b,p,eps,delta):
    A=a-1;m=a+1;E=b-m
    assert a>=4 and E>=0 and m<p
    X=np.eye(a,dtype=np.int64);Y=np.eye(b,dtype=np.int64);zero=np.zeros(3,dtype=np.int64)
    z=np.array([[1,j+1,(j+1)**2%p] for j in range(m)],dtype=np.int64)
    marks=[(X[j].copy(),Y[j].copy(),z[j]) for j in range(A)]
    marks.extend([(X[A].copy(),Y[A].copy(),z[A]),((X[A]+eps*X[0])%p,Y[A+1].copy(),z[A+1])])
    tiles,rest=core(A)
    dummy=[((X[i]+delta*X[l])%p,(Y[j]+delta*Y[k])%p,zero) for i,j,k,l in tiles]
    k=(2*A+1)%3;w=int(rest is not None);q,rho=divmod(E*k,3)
    perm=list(range(3))
    if w:
        i,j=rest; coord=next(v for v in range(3) if v not in (i,j))
        perm=[v for v in perm if v!=coord]+[coord]
    supports=[{perm[(t*k+u)%3] for u in range(k)} for t in range(E)]
    x0=np.arange(1,a+1,dtype=np.int64); coeff=[]
    for t,sp in enumerate(supports):
        col=m+t; reserved=sorted(set(range(3))-sp) if k else []
        rem=[v for v in range(A) if v not in reserved];i=rem.pop(0)
        dummy.append(((X[A]+X[i])%p,Y[col].copy(),zero))
        for j in range(0,len(rem),3):
            i,u,v=rem[j:j+3]
            dummy.extend([((X[i]+X[u])%p,Y[col].copy(),zero),((X[i]+X[v])%p,Y[col].copy(),zero)])
        if k==1:
            i,j=reserved;dummy.append(((X[i]+X[j])%p,Y[col].copy(),zero));coeff.append(int(x0[i]-x0[j]))
        elif k==2:coeff.append(int(x0[reserved[0]]))
        else:coeff.append(1)
    h=(E*k+w+2)//3
    for ell in range(h):
        y0=np.ones(b,dtype=np.int64)
        for t in range(E):y0[m+t]=pow(t+2,ell,p)*pow(coeff[t]%p,-1,p)%p
        dummy.append((x0.copy(),y0,zero))
    D=3*a*b-m*(a+b+1)
    assert D>=0 and len(dummy)==(D+2)//3
    return marks,dummy,D

@njit
def rank_mod(A,p):
    A=A.copy()%p;rows,cols=A.shape;r=0
    inv=np.zeros(p,np.int64)
    for i in range(1,p):
        for j in range(1,p):
            if i*j%p==1:inv[i]=j;break
    for c in range(cols):
        k=r
        while k<rows and A[k,c]==0:k+=1
        if k==rows:continue
        if k!=r:
            for j in range(c,cols):A[k,j],A[r,j]=A[r,j],A[k,j]
        v=inv[A[r,c]]
        for j in range(c,cols):A[r,j]=A[r,j]*v%p
        for k in range(r+1,rows):
            v=A[k,c]
            if v:
                for j in range(c,cols):A[k,j]=(A[k,j]-v*A[r,j])%p
        r+=1
        if r==rows:break
    return r

def derivative(factors,a,b,c,p):
    X=np.eye(a,dtype=np.int64);Y=np.eye(b,dtype=np.int64);Z=np.eye(c,dtype=np.int64)
    rows=[]
    for x,y,z in factors:
        if np.any(z):
            rows.extend(np.kron(np.kron(u,y),z)%p for u in X)
            rows.extend(np.kron(np.kron(x,v),z)%p for v in Y)
        rows.extend(np.kron(np.kron(x,y),w)%p for w in Z)
    return np.asarray(rows,dtype=np.int64)

def local(a,b,p):
    for eps,delta in product(range(1,7),repeat=2):
        marks,dummy,D=construct(a,b,p,eps,delta)
        m=a+1;base=derivative(marks,a,b,3,p);dm=derivative(dummy,a,b,3,p)
        rank0=rank_mod(base,p)
        if rank0!=m*(a+b+1):continue
        pref=rank_mod(np.vstack((base,dm[:3*(D//3)])),p)
        if pref!=rank0+3*(D//3):continue
        rank=rank_mod(np.vstack((base,dm)),p)
        if rank==3*a*b:return (eps,delta,rank0,pref,rank)
    raise RuntimeError((a,b,p,'no witness'))

def global_case(a,t,p,seed):
    b=(a+1)*t;c=(2*a-1)*t-a+2;assert c%3==0
    m=a+1;H=c//3;r=m*H;assert r*(a+b+c-2)==a*b*c
    rng=np.random.default_rng(seed)
    for attempt in range(1,6):
        x=rng.integers(0,p,(r,a),dtype=np.int64);y=rng.integers(0,p,(r,b),dtype=np.int64)
        z=rng.integers(0,p,(H,m,3),dtype=np.int64)
        ok=True
        for h in range(H):
            factors=[(x[j],y[j],z[h,j-h*m] if h*m<=j<(h+1)*m else np.zeros(3,dtype=np.int64)) for j in range(r)]
            if rank_mod(derivative(factors,a,b,3,p),p)!=3*a*b:ok=False;break
        if ok:return b,c,r,H,attempt
    raise RuntimeError((a,t,'global failure'))

if __name__=='__main__':
    for M in (3,4,5):core(M)
    print('EXACT_SPECIAL_CORE_TILINGS_VERIFIED 3/3',flush=True)
    cases=0
    for p in (101,1009):
        for a in range(4,14):
            for b in (a+1,a+2,a+3,a+5,a+8):
                out=local(a,b,p);cases+=1
                print('LOCAL',a,b,p,*out,flush=True)
    print('LOCAL_FULL_AND_PREFIX_VERIFIED',cases,flush=True)
    for a,t in [(4,2),(5,2),(6,2),(7,2),(9,2),(4,8),(6,5)]:
        out=global_case(a,t,101,20261202+a*100+t)
        print('GLOBAL_ACTUAL_COMMON_FACTORS',a,t,*out,flush=True)
    count=0
    for a in range(4,101):
        if (a+1)%3==0:continue
        for t in range(2*a,2*a+100):
            if (t+1)%3:continue
            b=(a+1)*t;c=(2*a-1)*t-a+2;r=(a+1)*c//3
            assert a<=b<=c<=(a-1)*(b-1) and 0<r<(a-1)*(b-1)
            assert r*(a+b+c-2)==a*b*c
            assert r//gcd(r,c)>a and r//gcd(r,b)>a and 2*r>a*b
            count+=1
    print('PERFECT_FAMILY_ARITHMETIC_VERIFIED',count,flush=True)
