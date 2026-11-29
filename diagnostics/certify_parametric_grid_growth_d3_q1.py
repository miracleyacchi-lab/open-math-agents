#!/usr/bin/env python3
"""Earlier base for the previously established d=3 grid increment.

A NEW 13-point local 5×3×3 GF(3) base (45 rows,47 columns) is
full row rank. Its common distinguished short vectors are exactly
(0,2,2) and (2,2,2), so the EXISTING 27×27 gadget from
certify_parametric_grid_growth_d3.py reuses all four new groups
UNCHANGED. One uniform construction now covers the infinite family
  (a,m,r)=(5+3t,21+12t,(7+4t)**2) for every t>=0.

No Lean acceptance of this new 5×3×3 base or all-t induction yet.
"""
from __future__ import annotations
from certify_parametric_grid_growth_d3 import GADGET,gf3_inverse

BASE = ((63,24,26),
  (231,0,3),
  (206,0,6),
  (215,0,18),
  (78,0,15),
  (184,0,17),
  (79,0,15),
  (229,10,0),
  (30,1,0),
  (59,23,0),
  (241,2,0),
  (212,3,0),
  (75,6,0))

def digit(word:int,n:int,k:int)->int:
    assert k<n
    return word//(3**k)%3

def unpack(word:int,n:int):
    return tuple(digit(word,n,k) for k in range(n))

def local_rows(t:int):
    a=5+3*t
    g=7+4*t
    U,V=[],[]
    for l in range(7):
        p=BASE[l]
        q=BASE[0 if l==0 else 6+l]
        U.append((unpack(p[2],3),unpack(p[0],5)+(0,)*(3*t)))
        V.append((unpack(q[1],3),unpack(q[0],5)+(0,)*(3*t)))
    for block in range(t):
        prefix=(0,)*(5+3*block)
        suffix=(0,)*(3*(t-block-1))
        for aa,bb,cc,dd in GADGET:
            U.append((bb,prefix+cc+suffix))
            V.append((aa,prefix+dd+suffix))
    assert len(U)==len(V)==g
    rows=[]
    for i in range(3):
        for j in range(3):
            for k in range(a):
                one=two=0
                for l,(bb,cc) in enumerate(U):
                    value=bb[j]*cc[k]%3
                    col=3*l+i
                    if value==1:one|=1<<col
                    if value==2:two|=1<<col
                for l,(aa,cc) in enumerate(V):
                    value=aa[i]*cc[k]%3
                    col=3*g+3*l+j
                    if value==1:one|=1<<col
                    if value==2:two|=1<<col
                value=unpack(BASE[0][1],3)[i]*unpack(BASE[0][2],3)[j]%3
                col=6*g+k
                if value==1:one|=1<<col
                if value==2:two|=1<<col
                assert (one&two)==0
                rows.append((one,two))
    assert len(rows)==9*a
    return rows,6*g+a

def main():
    assert len(BASE)==13
    assert unpack(BASE[0][1],3)==(0,2,2)
    assert unpack(BASE[0][2],3)==(2,2,2)
    assert all(y==0 for _,y,z in BASE[1:7])
    assert all(z==0 for _,y,z in BASE[7:])
    for t in range(6):
        rows,cols=local_rows(t)
        rank,checked=gf3_inverse(rows,cols)
        a=5+3*t
        g=7+4*t
        m=3*g
        assert a+2*m-2==9*a
        assert (a*m*m+a+2*m-3)//(a+2*m-2)==g*g
        assert rank==9*a
        print(f'D3_LOWER_BASE t={t} a={a} m={m} r={g*g} '
              f'local={len(rows)}x{cols} GF3_rank={rank} '
              f'inverse_entries={checked}',flush=True)
    print('D3_LOWER_BASE_FINITE_GF3_AUDITS_PASSED; NEW_LEAN_ACCEPTANCE_PENDING')

if __name__=='__main__':
    main()
