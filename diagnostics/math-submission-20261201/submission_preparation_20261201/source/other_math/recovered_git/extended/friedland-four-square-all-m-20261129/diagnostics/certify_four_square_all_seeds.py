#!/usr/bin/env python3
"""Exact four-slice square-family seed certificates over GF(2) and GF(3).

All factors are literal. The script independently reconstructs the actual
derivative matrix for both finite bases, their width-two border maps, and
their immediate full-tensor extensions; it computes an explicit right inverse
by exact prime-field Gauss-Jordan elimination and checks every AB=I entry.

No floating-point calculation, random search, third-party packages, hidden
inputs, or imported precomputed inverses. Passing these checks establishes
FINITE modular certificates; it is not Lean kernel acceptance of the
resulting all-width theorem.
"""
from __future__ import annotations

EVEN_BASE_BITS = (
    (1, 14, 11), (4, 9, 14), (13, 15, 13), (2, 15, 3),
    (11, 10, 6), (8, 2, 12), (6, 14, 15),
)
EVEN_EXTRA_BITS = (
    (9, 19, 29), (10, 22, 7), (3, 5, 59), (12, 9, 9),
)

ODD_BASE = (
    ((0,0,0,2), (2,0,2,0,1), (2,0,0,1,0)),
    ((0,1,0,1), (1,0,2,0,2), (2,1,1,0,2)),
    ((1,0,1,2), (0,0,0,1,2), (0,1,0,1,0)),
    ((0,1,1,0), (1,0,0,1,2), (0,2,0,0,2)),
    ((1,0,2,2), (2,0,0,1,2), (2,2,0,0,2)),
    ((1,1,2,1), (2,1,1,0,2), (2,1,2,1,2)),
    ((2,2,2,2), (2,1,2,0,0), (1,2,2,0,2)),
    ((0,1,1,1), (2,1,1,2,0), (0,1,0,1,1)),
    ((2,1,0,0), (1,2,2,1,1), (0,2,2,0,1)),
)
ODD_EXTRA = (
    ((2,1,1,2), (1,2,2,0,2,0,1), (0,1,1,2,1,1,2)),
    ((0,1,1,1), (2,2,2,2,1,0,0), (1,2,2,1,1,0,0)),
    ((0,2,0,1), (2,1,0,1,0,2,1), (1,1,1,1,1,1,2)),
    ((1,1,0,2), (0,2,1,2,0,1,0), (1,2,2,2,2,1,1)),
)

def unpack_bits(points: tuple[tuple[int,int,int],...], a: int, m: int):
    return tuple((
        tuple((x>>i)&1 for i in range(a)),
        tuple((y>>j)&1 for j in range(m)),
        tuple((z>>k)&1 for k in range(m))
    ) for x,y,z in points)

def tangent_rows(a: int, b: int, c: int, factors, prime: int) -> list[list[int]]:
    stride=a+b+c
    matrix=[]
    for i in range(a):
        for j in range(b):
            for k in range(c):
                row=[0]*(len(factors)*stride)
                for t,(x,y,z) in enumerate(factors):
                    start=t*stride
                    row[start+i]=(y[j]*z[k])%prime
                    row[start+a+j]=(x[i]*z[k])%prime
                    row[start+a+b+k]=(x[i]*y[j])%prime
                matrix.append(row)
    return matrix

def border_rows(a: int, d: int, h: int, base, extra, prime: int):
    size=d+h
    stride=a+2*size
    cols=len(extra)*stride+len(base)*2*h
    matrix=[]
    for i in range(a):
        for j in range(size):
            for k in range(size):
                if j>=h and k>=h:
                    continue
                row=[0]*cols
                for t,(x,y,z) in enumerate(extra):
                    start=t*stride
                    row[start+i]=(y[j]*z[k])%prime
                    row[start+a+j]=(x[i]*z[k])%prime
                    row[start+a+size+k]=(x[i]*y[j])%prime
                for t,(x,y,z) in enumerate(base):
                    start=len(extra)*stride+t*2*h
                    if j<h and k>=h:
                        row[start+j]=(x[i]*z[k-h])%prime
                    if j>=h and k<h:
                        row[start+h+k]=(x[i]*y[j-h])%prime
                matrix.append(row)
    return matrix

def verify_right_inverse(matrix, prime: int, label: str, rows: int, cols: int):
    n=len(matrix)
    m=len(matrix[0])
    assert n==rows and m==cols,(label,n,m,rows,cols)
    assert all(len(row)==m and all(0<=x<prime for x in row) for row in matrix)
    aug=[row[:]+[int(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    pivots=[]
    rk=0
    for col in range(m):
        pos=next((i for i in range(rk,n) if aug[i][col]),None)
        if pos is None:
            continue
        aug[rk],aug[pos]=aug[pos],aug[rk]
        inv=pow(aug[rk][col],-1,prime)
        if inv!=1:
            aug[rk]=[(x*inv)%prime for x in aug[rk]]
        for i in range(n):
            if i!=rk and aug[i][col]:
                factor=aug[i][col]
                aug[i]=[(v-factor*w)%prime for v,w in zip(aug[i],aug[rk])]
        pivots.append(col)
        rk+=1
        if rk==n:
            break
    assert rk==n, f"{label}: rank {rk}, required {n}"
    inverse=[[0]*n for _ in range(m)]
    for i,pivot in enumerate(pivots):
        inverse[pivot]=aug[i][m:]
    for i in range(n):
        for j in range(n):
            product=sum(matrix[i][k]*inverse[k][j] for k in pivots)%prime
            assert product==int(i==j),f"{label}: AB[{i},{j}]={product}"
    print(f"{label}: GF({prime}) A({n}x{m}) B({m}x{n})=I_{n}; verified {n*n} entries")
    return inverse

def extend(base,extra,h: int):
    return tuple(
        (x,(0,)*h+y,(0,)*h+z) for x,y,z in base
    )+tuple(extra)

def main() -> None:
    even_base=unpack_bits(EVEN_BASE_BITS,4,4)
    even_extra=unpack_bits(EVEN_EXTRA_BITS,4,6)
    odd_base=ODD_BASE
    odd_extra=ODD_EXTRA
    assert len(even_base)==7 and len(even_extra)==4
    assert len(odd_base)==9 and len(odd_extra)==4
    for base,extra,prime,d,rank in [
        (even_base,even_extra,2,4,7),
        (odd_base,odd_extra,3,5,9),
    ]:
        assert all(len(x)==4 and len(y)==d and len(z)==d for x,y,z in base)
        assert all(len(x)==4 and len(y)==d+2 and len(z)==d+2 for x,y,z in extra)
        assert all(all(0<=v<prime for v in x+y+z) for x,y,z in base+extra)
        verify_right_inverse(tangent_rows(4,d,d,base,prime),
                             prime,f"BASE 4x{d}x{d}",4*d*d,rank*(4+2*d))
        boundary_rows=4*((d+2)**2-d*d)
        boundary_cols=4*(4+2*(d+2))+rank*4
        verify_right_inverse(border_rows(4,d,2,base,extra,prime),
                             prime,f"BORDER d={d},h=2",boundary_rows,boundary_cols)
        m=d+2
        verify_right_inverse(tangent_rows(4,m,m,extend(base,extra,2),prime),
                             prime,f"DIRECT 4x{m}x{m}",4*m*m,(rank+4)*(4+2*m))
    assert all((4*m*m+(4+2*m-2)-1)//(4+2*m-2)==2*m-1
               for m in range(4,501))
    print("DIMENSION_CEILING_CHECK 4<=m<=500: r(4,m)=2*m-1")
    print("FOUR_SQUARE_ALL_FINITE_SEEDS_EXACT_VERIFIED")
    print("LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED")

if __name__=="__main__":
    main()
