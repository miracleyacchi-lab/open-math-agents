"""Exact original derivative certificates for 3 slices, m=a+k <= 2a-3.
Depends only on numpy, numba and verify_friedland_overmarked_three.py.
"""
from verify_friedland_overmarked_three import rectangle, rank_mod, derivative, SPECIAL
import numpy as np
from itertools import combinations,product
from math import gcd

# Explicit L triples, (anchor row,anchor col,horizontal col,vertical row).
# First component M is ordinary group size, second J is remaining double-mark rows.
TILES={
(3,0): ([(0,1,2,2),(1,0,2,2)],[]),
(4,0): ([(0,1,2,2),(1,0,3,3),(2,3,0,0),(3,2,1,1)],[]),
(5,0): ([(0,1,2,2),(0,3,4,1),(1,0,2,2),(2,3,4,4),(3,0,1,4),(3,4,2,1)],[(4,1),(4,2)]),
(3,2): ([(0,1,2,2),(1,0,2,2),(1,4,3,2),(2,5,3,1)],[(1,6),(2,6)]),
(4,2): ([(0,1,2,2),(3,0,1,1),(1,3,4,0),(2,4,0,3),(2,5,3,1),(3,2,5,1),(1,7,6,2),(3,6,7,2)],[]),
(5,2): ([(0,1,2,2),(0,3,4,1),(2,0,3,1),(4,0,3,3),(3,1,2,4),(1,2,4,4),(2,4,5,3),(1,7,5,2),(3,5,7,4),(4,6,7,1),(2,8,6,1),(3,8,6,4)],[]),
}
for M,(ts,r) in SPECIAL.items():TILES[M,1]=(ts,[] if r is None else [r])

def core(A,k):
    M=3+A%3;J=k%3;groups=[list(range(M))]+[list(range(i,i+3)) for i in range(M,A,3)]
    ts,rs=TILES[M,J]; cols=list(range(M))+list(range(A,A+2*J))
    tiles=[(i,cols[j],cols[l],v) for i,j,l,v in ts]
    rest=[(i,cols[j]) for i,j in rs]
    for i,rows in enumerate(groups):
        for j,columns in enumerate(groups):
            if i==j==0:continue
            if i==j:
                u,v,w=rows;tiles.extend([(u,v,w,w),(v,u,w,w)])
            else:tiles.extend(rectangle(rows,columns))
        if i!=0:
            for j in range(k):tiles.extend(rectangle(rows,[A+2*j,A+2*j+1]))
    # Additional batches of six extra columns, row zero omitted.
    for j in range(A+2*J,A+2*k,3):tiles.extend(rectangle(list(range(1,M)),list(range(j,j+3))))
    cells=[p for i,j,l,v in tiles for p in [(i,j),(i,l),(v,j)]]+rest
    expected={(i,j) for i in range(A) for j in range(A+2*k) if i!=j and not(i==0 and j>=A)}
    assert len(cells)==len(set(cells)) and set(cells)==expected,(A,k)
    assert len(rest)==len(cells)%3
    for i,j,l,v in tiles:
        assert len({i,j,l})==3 and len({i,j,v})==3
    if len(rest)==2:assert set(rest[0])!=set(rest[1])
    return tiles,rest

def construct(a,b,k,p,eps,delta):
    A=a-k;m=a+k;E=b-m;assert A>=3 and k>=0 and E>=0 and m+E+2<p
    X=np.eye(a,dtype=np.int64);Y=np.eye(b,dtype=np.int64);zero=np.zeros(3,dtype=np.int64)
    z=np.array([[1,j+1,(j+1)**2%p] for j in range(m)],dtype=np.int64)
    marks=[(X[j].copy(),Y[j].copy(),z[j]) for j in range(A)]
    for i in range(k):
        j=A+2*i;row=A+i
        marks.extend([(X[row].copy(),Y[j].copy(),z[j]),((X[row]+eps*X[0])%p,Y[j+1].copy(),z[j+1])])
    tiles,rest=core(A,k)
    dummy=[((X[i]+delta*X[v])%p,(Y[j]+delta*Y[l])%p,zero) for i,j,l,v in tiles]
    # Each triple of double-marked rows has three independent annihilator lines.
    # Remaining double rows pair with single ordinary rows. The unprocessed
    # ordinary remainder has j labels and residual dimension 3-j.
    j=(A-k%3)%3;K=0 if j==0 else 3-j;w=len(rest);q,rho=divmod(E*K,3)
    x0=np.arange(1,a+1,dtype=np.int64);coeff=[]
    if w:
        # Coordinates in basis z[0:3] of the central image of the remaining lines.
        # Nonzero x0,y0 factors do not alter its span.
        V=np.asarray([z[:3]@np.cross(z[i],z[l])%p for i,l in rest],dtype=np.int64)
        I=next(I for I in combinations(range(3),w) if rank_mod(V[:,I],p)==w)
    else:I=()
    low=next(L for L in combinations(range(3),3-rho) if (set(I)<=set(L) if w+rho<=3 else set(L)<=set(I)))
    perm=[i for i in range(3) if i not in low]+list(low)
    supports=[{perm[(t*K+u)%3] for u in range(K)} for t in range(E)]
    for t,sp in enumerate(supports):
        col=m+t;reserved=sorted(set(range(3))-sp) if K else []
        rem=[v for v in range(A) if v not in reserved]
        for i in range(0,k-k%3,3):dummy.append(((X[A+i]+X[A+i+1]+X[A+i+2])%p,Y[col].copy(),zero))
        for i in range(k-k%3,k):
            v=rem.pop(0);dummy.append(((X[A+i]+X[v])%p,Y[col].copy(),zero))
        for i in range(0,len(rem),3):
            v,u,l=rem[i:i+3];dummy.extend([((X[v]+X[u])%p,Y[col].copy(),zero),((X[v]+X[l])%p,Y[col].copy(),zero)])
        if K==1:
            v,u=reserved;dummy.append(((X[v]+X[u])%p,Y[col].copy(),zero));coeff.append(int(x0[v]-x0[u]))
        elif K==2:coeff.append(int(x0[reserved[0]]))
        else:coeff.append(1)
    h=(E*K+w+2)//3
    for ell in range(h):
        y0=np.ones(b,dtype=np.int64)
        for t in range(E):y0[m+t]=pow(t+2,ell,p)*pow(coeff[t]%p,-1,p)%p
        dummy.append((x0.copy(),y0,zero))
    D=3*a*b-m*(a+b+1)
    assert D==m*(A-1)+E*(2*A+k) and len(dummy)==(D+2)//3
    return marks,dummy,D

def local(a,b,k,p):
    for eps,delta in product(range(1,7),repeat=2):
        marks,dummy,D=construct(a,b,k,p,eps,delta)
        m=a+k;base=derivative(marks,a,b,3,p);dm=derivative(dummy,a,b,3,p)
        rank0=rank_mod(base,p)
        if rank0!=m*(a+b+1):continue
        pref=rank_mod(np.vstack((base,dm[:3*(D//3)])),p)
        if pref!=rank0+3*(D//3):continue
        rank=rank_mod(np.vstack((base,dm)),p)
        if rank==3*a*b:return eps,delta,rank0,pref,rank
    raise RuntimeError((a,b,k,p,'no witness'))

def global_case(a,k,t,p,seed):
    m=a+k;b=m*t;c=(3*a-m)*t-a+2;assert c%3==0
    H=c//3;r=m*H;assert r*(a+b+c-2)==a*b*c
    assert a<=b<=c<=(a-1)*(b-1)
    rng=np.random.default_rng(seed)
    for attempt in range(1,6):
        x=rng.integers(0,p,(r,a),dtype=np.int64);y=rng.integers(0,p,(r,b),dtype=np.int64);z=rng.integers(0,p,(H,m,3),dtype=np.int64)
        ok=True
        for h in range(H):
            factors=[(x[j],y[j],z[h,j-h*m] if h*m<=j<(h+1)*m else np.zeros(3,dtype=np.int64)) for j in range(r)]
            if rank_mod(derivative(factors,a,b,3,p),p)!=3*a*b:ok=False;break
        if ok:return b,c,r,H,attempt
    raise RuntimeError((a,k,t,'global failure'))

if __name__=='__main__':
    for A in range(3,51):
        for k in range(31):core(A,k)
    print('EXACT_CORE_TILINGS_VERIFIED',48*31,flush=True)
    cases=0
    for p in (101,1009):
        for A in range(3,10):
            for k in range(0,7):
                a=A+k;m=a+k
                for b in (m,m+1,m+4):
                    out=local(a,b,k,p);cases+=1
                    print('LOCAL',a,b,k,p,*out,flush=True)
    print('LOCAL_FULL_AND_PREFIX_VERIFIED',cases,flush=True)
    count=0
    for a,k in [(5,2),(6,2),(8,2),(9,2)]:
        t=next(t for t in range(1,10) if ((3*a-a-k)*t-a+2)%3==0 and (3*a-a-k)*t-a+2>=(a+k)*t)
        out=global_case(a,k,t,101,20261202+a*100+k)
        print('GLOBAL_ACTUAL_COMMON_FACTORS',a,k,t,*out,flush=True);count+=1
    print('GLOBAL_VERIFIED',count,flush=True)
