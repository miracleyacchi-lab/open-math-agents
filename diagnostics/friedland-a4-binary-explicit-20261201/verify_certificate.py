#!/usr/bin/env python3
"""Standalone exact certificate for binary-base 4 x m x m witnesses.

No third-party dependencies, floating point, random tests, or theorem assumptions
for the finite computations. Unbounded statement additionally needs induction.
"""
from itertools import permutations

X = ((1,0,0,1),(0,1,0,0),(1,1,0,0),(0,1,1,0),(0,1,1,1))
Y = ((0,1,0),(1,1,0),(1,1,1),(1,1,1),(1,0,0))
Z = ((1,0,1),(1,1,1),(0,1,0),(1,0,0),(0,1,1))

def trim(v):
    v=list(v)
    while len(v)>1 and v[-1]==0:v.pop()
    return tuple(v)

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])

def neg(a):return tuple(-x for x in a)

def sub(a,b):return add(a,neg(b))

def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return trim(z)

def scale(a,q):return trim([q*v for v in a])

def sum_poly(v):
    s=(0,)
    for x in v:s=add(s,x)
    return s

def det_poly5(A):
    s=(0,)
    for sigma in permutations(range(5)):
        term=(1,)
        for i in range(5):term=mul(term,A[i][sigma[i]])
        parity=sum(sigma[i]>sigma[j] for i in range(5) for j in range(i+1,5))%2
        s=add(s,scale(term,-1 if parity else 1))
    return s

def base_tangent_rows():
    # Each row in the 36-by-50 Jacobian, GF(2) packed little-endian.
    for i in range(4):
        for j in range(3):
            for k in range(3):
                word=0
                for t in range(5):
                    start=t*10
                    if Y[t][j] and Z[t][k]:word|=1<<(start+i)
                    if X[t][i] and Z[t][k]:word|=1<<(start+4+j)
                    if X[t][i] and Y[t][j]:word|=1<<(start+7+k)
                yield word

def base_columns_rank_gf2():
    rows=list(base_tangent_rows())
    pivots=[]
    lead=0
    for col in range(50):
        find=next((i for i in range(lead,36) if rows[i]>>col&1),None)
        if find is None:continue
        rows[lead],rows[find]=rows[find],rows[lead]
        for i in range(lead+1,36):
            if rows[i]>>col&1:rows[i]^=rows[lead]
        pivots.append(col)
        lead+=1
        if lead==36:break
    assert lead==36,(lead,pivots)
    assert len(pivots)==36
    return pivots

def cofactor(W):
    # Projection pi_h(x) = (x2-h*x0, x3-h*x1); (const,h) tuples.
    A=[[(X[t][2+a]*W[t][j],-X[t][a]*W[t][j]) for t in range(5)]
       for a in range(2) for j in range(3)]
    C=[scale(det_poly5([A[j] for j in range(6) if j!=i]), -1 if i%2 else 1)
       for i in range(6)]
    for t in range(5):
        assert sum_poly([mul(C[i],A[i][t]) for i in range(6)])==(0,),(t,W)
    return C[:3],C[3:]

def eval_poly(a,h):
    z=0
    for v in a[::-1]:z=z*h+v
    return z

def main():
    cols=base_columns_rank_gf2()
    Y0,Y1=cofactor(Y)
    Z0,Z1=cofactor(Z)
    D=sub(mul(Y0[0],Z1[0]),mul(Y1[0],Z0[0]))
    assert D==(0,0,0,0,0,1,2,1),D
    for h in range(1,101):
        assert eval_poly(D,h)==h**5*(h+1)**2
    print('BINARY_BASE_GF2_FULL_ROW_RANK_36_OF_36')
    print('PIVOT_COLUMNS_0_BASED',cols)
    print('TWO_6x5_COFACTOR_KERNEL_IDENTITIES_OVER_Z[h]')
    print('COUPLING_POLYNOMIAL=',D, '= h^5 (h+1)^2')
    print('NONZERO_FOR_ALL_POSITIVE_INTEGERS_BY_FACTOR_SIGNS')
    print('INFINITE_RESULT_REQUIRES_PAPER_INDUCTION_NOT_LEAN_KERNEL_ACCEPTED')

if __name__=='__main__':main()