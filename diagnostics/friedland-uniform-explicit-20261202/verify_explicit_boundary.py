#!/usr/bin/env python3
"""Rebuild the actual rank-one tangent Jacobian of THEOREMS.md in GF(101).
The uniform theorem follows from the symbolic quotient proof, not finite tests.
No NumPy, no random factors.
"""
P=101
def factors(a,b,c):
    p,q=a-1,b-1; B=p*q; assert 2<=a<=b and 1<=c<=B+1
    z0=[0]*c
    if c==B+1:z0[B]=1
    pts=[([1]+[0]*p,[1]+[0]*q,z0)]
    for i in range(1,p+1):
        for j in range(1,q+1):
            x=[0]*a; y=[0]*b; z=[0]*c
            x[0]=j;x[i]=1;y[0]=i;y[j]=1
            idx=(i-1)*q+j-1
            if idx<c:z[idx]=1
            pts.append((x,y,z))
    assert len(pts)==B+1
    return pts

def rank(A):
    M=[list(row) for row in A];n=len(M);cols=len(M[0]);r=0
    for j in range(cols):
        t=next((i for i in range(r,n) if M[i][j]%P),None)
        if t is None:continue
        M[r],M[t]=M[t],M[r]
        v=pow(M[r][j]%P,-1,P)
        for i in range(r+1,n):
            q=M[i][j]*v%P
            if q:
                M[i][j]=0
                for k in range(j+1,cols):M[i][k]=(M[i][k]-q*M[r][k])%P
        r+=1
        if r==n:break
    return r

def local(a,b,mark):
    pts=factors(a,b,(a-1)*(b-1))
    N=a*b; r=len(pts)
    X,Y,_=pts[mark]
    return [[*[(x[i]*y[j])%P for x,y,z in pts],
             *[Y[j] if t==i else 0 for t in range(a)],
             *[X[i] if t==j else 0 for t in range(b)]]
            for i in range(a) for j in range(b)]

def full(a,b,c):
    pts=factors(a,b,c); n=len(pts); cols=n*(a+b+c)
    out=[]
    for i in range(a):
        for j in range(b):
            for k in range(c):
                v=[0]*cols
                for t,(x,y,z) in enumerate(pts):
                    off=t*(a+b+c)
                    v[off+i]=y[j]*z[k]%P
                    v[off+a+j]=x[i]*z[k]%P
                    v[off+a+b+k]=x[i]*y[j]%P
                out.append(v)
    return out

checks=0
for a,b in ((3,3),(3,4),(3,7),(4,4),(4,6),(5,5),(5,7),(6,6),(7,9),(8,8)):
    B=(a-1)*(b-1)
    for mark in (1,1+B//2,B):
        assert rank(local(a,b,mark))==a*b
        checks+=1
    if a*b*(B+1)<=160:
        for c in sorted(set((1,max(1,B//2),B,B+1))):
            assert rank(full(a,b,c))==a*b*c
            checks+=1
print('EXPLICIT_UNIVERSAL_BOUNDARY_REGRESSION_GF101_PASSED',checks)
