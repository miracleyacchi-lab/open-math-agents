#!/usr/bin/env python3
"""Exact GF(3) second parametric grid growth for Friedland square tensors.

Published base: 8×33×33 kernel-checked local 8×3×3 grid certificate, 21
factor points in eight_33_points.json (fork CI run 46203809329).
Each extra t increases a by 3, each long axis by 12 and grid size by 4:
  a=8+3*t, m=33+12*t, r=(11+4*t)**2.
The local Jacobian is a direct sum of the original 72×74 block
and t copies of one exact 27×27 GF(3) invertible block.

The present script rechecks literal gadget entries, all 729 GF(3)
inverse equations, each actual full local Jacobian and independent
right inverse for t=0..7 using only the Python standard library.
Finite tests are NOT a proof of the symbolic all-t block decomposition,
which requires the support argument in PARAMETRIC_GRID_GROWTH_D3.md.
"""
from __future__ import annotations
import json
from pathlib import Path

BASE_POINTS = tuple(tuple(z) for z in json.loads(
    Path(__file__).with_name("eight_33_points.json").read_text(encoding="utf-8")))
assert len(BASE_POINTS) == 21 and all(len(q) == 14 for q in BASE_POINTS)

# (a_group,b_group,c_for_U,c_for_V); mod 3.
GADGET = (((2,2,1),(0,2,1),(1,2,1),(2,2,1)),
  ((0,2,1),(0,1,1),(1,0,1),(2,1,0)),
  ((1,0,1),(1,2,1),(2,0,0),(2,0,1)),
  ((0,1,0),(1,0,1),(0,1,2),(0,2,0)))
GADGET_ROWS = (20935094679,14880348,10490113899,62805186405,43046748,31467153834,188415537939,129671658,94402522791,401887495,565649857173,31886469,1205369587,1696944788625,86095800,3616044931,5090835960111,261471249,21724599493,420901275,10484268057,65172919789,1248355155,31424113386,195518567881,3749848185,94281891741)
GADGET_INVERSE = (4349852744050,5159671968716,1509275651699,5370695676679,7536754022705,1696012326099,3114244111308,1509156258917,1132817523698,5370695669642,3990709693122,3097699672520,3114244106745,3775800442676,6027646185776,5370695669652,3114244118672,3114244113748,4763503258490,6586818649029,2507280891435,12,5370695682096,5370695664276,4768152245306,1624989099708,5704485398586)

def ternary(word: int, index: int) -> int:
    return (word // (3**index)) % 3

def add(A,B):
    a,b=A; c,d=B
    ones=(a&~(c|d))|(c&~(a|b))|(b&d)
    twos=(b&~(c|d))|(d&~(a|b))|(a&c)
    assert not (ones&twos)
    return ones,twos

def neg(A):
    return A[1],A[0]

def gf3_inverse(rows, cols):
    n=len(rows)
    aug=[(o|(1<<(cols+i)),t) for i,(o,t) in enumerate(rows)]
    pivots=[]
    rank=0
    for col in range(cols):
        if rank==n: break
        bit=1<<col
        idx=next((i for i in range(rank,n) if (aug[i][0]|aug[i][1])&bit),None)
        if idx is None:continue
        aug[rank],aug[idx]=aug[idx],aug[rank]
        if aug[rank][1]&bit:aug[rank]=neg(aug[rank])
        assert aug[rank][0]&bit
        for i in range(n):
            if i==rank:continue
            if aug[i][0]&bit:aug[i]=add(aug[i],neg(aug[rank]))
            elif aug[i][1]&bit:aug[i]=add(aug[i],aug[rank])
        pivots.append(col)
        rank+=1
    assert rank==n,('rank-deficient',rank,n)
    mask=(1<<n)-1
    B=[((aug[i][0]>>cols)&mask,(aug[i][1]>>cols)&mask)
       for i in range(n)]
    for i,(o,t) in enumerate(rows):
        result=(0,0)
        for k,c in enumerate(pivots):
            bit=1<<c
            if o&bit:result=add(result,B[k])
            elif t&bit:result=add(result,neg(B[k]))
        assert result==(1<<i,0),('inverse-failed',i)
    return rank,n*n


def gadget_row(i: int,j: int,k: int) -> tuple[int,...]:
    a0=BASE_POINTS[0][8:11]  # distinguished 3-vector in mode one of cell
    b0=BASE_POINTS[0][11:14] # distinguished 3-vector in mode two of cell
    row=[a0[i]*b0[j]*int(l==k)%3 for l in range(3)]
    for a,b,c,cc in GADGET:
        row.extend(b[j]*c[k]*int(q==i)%3 for q in range(3))
    for a,b,c,cc in GADGET:
        row.extend(a[i]*cc[k]*int(q==j)%3 for q in range(3))
    assert len(row)==27
    return tuple(row)

def gadget_check()->None:
    matrix=tuple(gadget_row(i,j,k)
      for i in range(3) for j in range(3) for k in range(3))
    assert tuple(sum(v*3**j for j,v in enumerate(row))
                 for row in matrix)==GADGET_ROWS
    assert len(GADGET_INVERSE)==27
    for i in range(27):
        for j in range(27):
            result=sum(matrix[i][k]*ternary(GADGET_INVERSE[k],j)
                       for k in range(27))%3
            assert result==int(i==j),("gadget A*B",i,j,result)
    print("GRID_D3_GADGET_27x27_RIGHT_INVERSE_VERIFIED 729 entries",flush=True)

def factors(t:int):
    a=8+3*t
    g=11+4*t
    U,V=[],[]
    for l in range(11):
        old_index=0 if l==0 else 10+l
        U.append((tuple(BASE_POINTS[l][11:14]),
                  tuple(BASE_POINTS[l][:8])+(0,)*(3*t)))
        V.append((tuple(BASE_POINTS[old_index][8:11]),
                  tuple(BASE_POINTS[old_index][:8])+(0,)*(3*t)))
    for block in range(t):
        prefix=(0,)*(8+3*block)
        suffix=(0,)*(3*(t-block-1))
        for aa,bb,cc,dd in GADGET:
            U.append((bb,prefix+cc+suffix))
            V.append((aa,prefix+dd+suffix))
    assert len(U)==len(V)==g
    return U,V,a,g

def local_rows(t:int):
    U,V,a,g=factors(t)
    n=9*a
    cols=6*g+a
    matrix=[]
    for i in range(3):
        for j in range(3):
            for k in range(a):
                one=two=0
                for l,(bb,cc) in enumerate(U):
                    value=bb[j]*cc[k]%3
                    col=3*l+i
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                for l,(aa,cc) in enumerate(V):
                    value=aa[i]*cc[k]%3
                    col=3*g+3*l+j
                    if value==1: one|=1<<col
                    if value==2: two|=1<<col
                value=BASE_POINTS[0][8+i]*BASE_POINTS[0][11+j]%3
                col=6*g+k
                if value==1: one|=1<<col
                if value==2: two|=1<<col
                assert one&two==0
                matrix.append((one,two))
    assert len(matrix)==n
    return matrix,cols

def support_check(t:int)->None:
    U,V,a,g=factors(t)
    for l in range(g):
        owner=0 if l<11 else 1+(l-11)//4
        for _,factor in (U[l],V[l]):
            for k,value in enumerate(factor):
                position=0 if k<8 else 1+(k-8)//3
                assert value==0 or position==owner,("off-block support",t,l,k)

def main()->None:
    assert BASE_POINTS[0][8:11] == (0,2,2)
    assert BASE_POINTS[0][11:14] == (2,2,2)
    gadget_check()
    for t in range(8):
        support_check(t)
        rows,cols=local_rows(t)
        rank,checks=gf3_inverse(rows,cols)
        a=8+3*t
        g=11+4*t
        m=3*g
        assert a+2*m-2==9*a
        assert (a*m*m+(a+2*m-2)-1)//(a+2*m-2)==g*g
        assert rank==9*a
        print(f"GRID_D3 t={t} a={a} m={m} rank={g*g} "
              f"local={len(rows)}x{cols} GF3_full_rank={rank} "
              f"inverse_entries={checks}",flush=True)
    print("GRID_D3_TESTS_SUCCESS: full mathematical all-t conclusion")
    print("requires symbolic block support induction; NOT Lean-accepted.")

if __name__=="__main__":
    main()
