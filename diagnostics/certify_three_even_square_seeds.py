#!/usr/bin/env python3
"""Independent exact GF(3) 3x4x4 tensor base and 3x4->3x6 border.

6 literal rank-one base points, 3 literal new points, and no floating
point / external dependencies. For each of the 48x66 base, 60x69 border,
108x135 extension matrices compute an actual GF(3) right inverse and
verify ALL entries of A*B=I. Arithmetic audit, NOT Lean kernel approval.
"""
from __future__ import annotations

OLD = (((0,2,2),(2,2,2,2),(2,0,1,2)),((2,2,0),(2,0,0,1),(0,1,2,0)),((2,2,0),(1,1,1,1),(1,0,2,0)),((2,1,0),(2,0,2,2),(2,1,0,2)),((2,1,1),(2,1,1,1),(0,2,2,0)),((2,1,2),(1,0,2,1),(0,2,0,2)))
EXTRA = (((1,0,0),(2,1,1,0,1,2),(2,0,0,1,2,1)),((0,1,2),(0,2,0,1,2,2),(0,1,1,2,0,2)),((0,1,1),(1,0,1,1,1,0),(1,2,2,0,2,2)))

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
    a,d,h,p=3,4,2,3
    assert len(OLD)==6 and len(EXTRA)==3
    assert all(len(x)==3 and len(y)==4 and len(z)==4 for x,y,z in OLD)
    assert all(len(x)==3 and len(y)==6 and len(z)==6 for x,y,z in EXTRA)
    assert all(0<=v<p for points in (OLD,EXTRA) for x,y,z in points for v in x+y+z)
    base=tangent_rows(a,d,d,OLD,p)
    bd=border_rows(a,d,h,OLD,EXTRA,p)
    extended=extend(OLD,EXTRA,h)
    full=tangent_rows(a,d+h,d+h,extended,p)
    verify_right_inverse(base,p,"BASE 3x4x4",48,66)
    verify_right_inverse(bd,p,"BORDER 3x4→3x6",60,69)
    verify_right_inverse(full,p,"DIRECT 3x6x6",108,135)
    for t in range(500):
        m=4+2*t
        n=3*m*m
        den=3+2*m-2
        rank=(n+den-1)//den
        assert rank==6+3*t
    print("THREE_EVEN_SQUARE_FINITE_MOD3_CERTIFICATES_VERIFIED")
    print("LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED")

if __name__=="__main__": main()
