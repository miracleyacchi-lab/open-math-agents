#!/usr/bin/env python3
"""Recompute the 7x28x28 tangent rank over F_5 from a compact factor list.

All operations are exact; each coordinate occupies one four-bit lane, 0..4.
A random collection of scalar operations and tangent entries is checked by
ordinary Python modular arithmetic before the rank calculation.
"""
import json, random, time
from pathlib import Path
A, M, R = 7, 28, 90
ROWS = A * M * M
COLS = R * (A + 2*M)
MASK = sum(1 << (4*i) for i in range(ROWS))
INV = (0,1,3,2,4)

def packed_add(u, v):
    s = u + v
    b0 = s & MASK
    b1 = (s >> 1) & MASK
    b2 = (s >> 2) & MASK
    b3 = (s >> 3) & MASK
    carry5 = b3 | (b2 & (b0 | b1))
    return s - 5*carry5

def packed_mul(x, c):
    if c == 0: return 0
    if c == 1: return x
    x2 = packed_add(x,x)
    if c == 2: return x2
    if c == 3: return packed_add(x2,x)
    if c == 4: return packed_add(x2,x2)
    raise AssertionError('invalid field coefficient')

def tangent_columns(X,Y,Z):
    for x,y,z in zip(X,Y,Z):
        yz = sum((yj*zk % 5) << (4*(j*M+k))
                 for j,yj in enumerate(y) for k,zk in enumerate(z))
        for i in range(A):
            yield yz << (4*i*M*M)
        for j in range(M):
            yield sum((xi*zk % 5) << (4*(i*M*M+j*M+k))
                      for i,xi in enumerate(x) for k,zk in enumerate(z))
        for k in range(M):
            yield sum((xi*yj % 5) << (4*(i*M*M+j*M+k))
                      for i,xi in enumerate(x) for j,yj in enumerate(y))

def rank_gf5(columns):
    basis = {}
    for vec in columns:
        while vec:
            pivot = (vec.bit_length()-1)//4
            lead = (vec >> (4*pivot)) & 15
            assert 1 <= lead <= 4
            b = basis.get(pivot)
            if b is None:
                nv = packed_mul(vec, INV[lead])
                basis[pivot] = (None,nv,packed_mul(nv,2),packed_mul(nv,3),packed_mul(nv,4))
                break
            vec = packed_add(vec, b[5-lead])
    return len(basis)

def main():
    data = json.loads(Path(__file__).with_name('Tensor_7_28_factors_GF5.json').read_text('utf-8'))
    X,Y,Z = (data[k] for k in ('x','y','z'))
    assert len(X)==len(Y)==len(Z)==R
    assert all(len(x)==A for x in X)
    assert all(len(y)==len(z)==M for y,z in zip(Y,Z))
    assert all(0<=v<=4 for rows in (X,Y,Z) for row in rows for v in row)
    # Independent reference implementation: scalar mod-5 arithmetic, no packing.
    rg = random.Random(1140)
    for _ in range(2000):
        n = rg.randrange(1, min(ROWS,300))
        a = [rg.randrange(5) for _ in range(n)]
        b = [rg.randrange(5) for _ in range(n)]
        av=sum(v << (4*i) for i,v in enumerate(a))
        bv=sum(v << (4*i) for i,v in enumerate(b))
        assert packed_add(av,bv)==sum((v+w)%5 << (4*i) for i,(v,w) in enumerate(zip(a,b)))
        scalar=rg.randrange(5)
        assert packed_mul(av,scalar)==sum(v*scalar%5 << (4*i) for i,v in enumerate(a))
    # Check sample tangent columns entry by entry without packed arithmetic.
    columns=list(tangent_columns(X,Y,Z))
    assert len(columns)==COLS
    for _ in range(2000):
        t=rg.randrange(R); direction=rg.randrange(A+2*M)
        i=rg.randrange(A); j=rg.randrange(M); k=rg.randrange(M)
        if direction<A: expected=(Y[t][j]*Z[t][k]%5 if direction==i else 0)
        elif direction<A+M: expected=(X[t][i]*Z[t][k]%5 if direction-A==j else 0)
        else: expected=(X[t][i]*Y[t][j]%5 if direction-A-M==k else 0)
        col=columns[t*(A+2*M)+direction]
        observed=(col >> (4*(i*M*M+j*M+k)))&15
        assert observed==expected
    start=time.perf_counter()
    found=rank_gf5(columns)
    print(f'OK: packed GF(5) arithmetic & entries passed reference cross-checks')
    print(f'OK: 7x28x28 tangent rank {found}/{ROWS}; {COLS} columns; {time.perf_counter()-start:.1f}s')
    assert found==ROWS

if __name__=='__main__': main()
