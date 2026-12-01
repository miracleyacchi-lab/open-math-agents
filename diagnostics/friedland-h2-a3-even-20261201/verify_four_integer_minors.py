#!/usr/bin/env python3
"""Exact 12x12 determinant check for all 3 x even x even tensor widths (stdlib only)."""
A = ([[3,3,2],[2,1,2],[3,0,1]], [[1,0],[0,3],[1,3]], [[2,0],[1,1],[3,2]])
B = ([[2,0,3],[1,3,2],[3,2,3]], [[3,0],[1,3],[3,3]], [[1,1],[1,3],[2,3]])

def local(P):
    X,Y,Z=P
    M=[[0]*21 for _ in range(12)]
    for i in range(3):
        for j in range(2):
            for k in range(2):
                h=4*i+2*j+k
                for t in range(3):
                    M[h][7*t+i]=Y[t][j]*Z[t][k]
                    M[h][7*t+3+j]=X[t][i]*Z[t][k]
                    M[h][7*t+5+k]=X[t][i]*Y[t][j]
    return M

def mixed(P,Q):
    X,Y,_=P
    X2,_,Z2=Q
    M=[[0]*12 for _ in range(12)]
    for i in range(3):
        for j in range(2):
            for k in range(2):
                h=4*i+2*j+k
                for t in range(3):
                    M[h][2*t+k]=X[t][i]*Y[t][j]
                    M[h][6+2*t+j]=X2[t][i]*Z2[t][k]
    return M

def det_bareiss(M):
    n=len(M)
    assert all(len(row)==n for row in M)
    A=[row[:] for row in M]
    sign=1
    prev=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if A[i][k]!=0),None)
        if pivot is None:
            return 0
        if pivot!=k:
            A[k],A[pivot]=A[pivot],A[k]
            sign=-sign
        d=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                numer=A[i][j]*d-A[i][k]*A[k][j]
                q,r=divmod(numer,prev)
                assert r==0, 'fraction-free integer division failed'
                A[i][j]=q
            A[i][k]=0
        prev=d
    return sign*A[n-1][n-1]

records=[
    ('A-local',local(A),[0,1,2,4,6,7,8,9,10,12,14,17],-279936),
    ('B-local',local(B),[0,1,2,4,5,7,8,9,10,12,14,17],70150212),
    ('A-B-mixed',mixed(A,B),list(range(12)),-231336),
    ('B-A-mixed',mixed(B,A),list(range(12)),5552064),
]
for name,M,cols,expected in records:
    sub=[[row[j] for j in cols] for row in M]
    actual=det_bareiss(sub)
    assert actual==expected,(name,actual,expected)
    print(name,actual,actual%101,'CERTIFIED')
print('FOUR_EXACT_INTEGER_CERTIFICATES_VERIFIED')
