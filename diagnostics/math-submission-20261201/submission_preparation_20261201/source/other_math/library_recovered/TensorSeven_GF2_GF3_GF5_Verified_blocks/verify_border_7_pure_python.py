#!/usr/bin/env python3
"""Pure-standard-library independent GF(3) check for the 7x28 or 7x29 border.

Reconstructs all 840x859 tangent coefficients from 0/1/2 factors, then checks
all 840 columns of the supplied 859x840 right-inverse matrix B using bitplanes.
No numpy, sympy, external libraries, floating point, or randomness.
"""
from pathlib import Path
import json, time, sys

m = int(sys.argv[1]) if len(sys.argv) > 1 else 29
if m not in (28,29): raise SystemExit('usage: python verify_border_7_pure_python.py [28|29]')
D=json.loads(Path(__file__).with_name(f'Tensor_7_{m}_border_F3_certificate.json').read_text('utf8'))
A,d,h,base,extra=(D[k] for k in ('a','d','h','base','extra'))
assert (A,d,h,base,extra)==(7,m,2,90 if m==28 else 94,7)
R=A*(h*(h+d)+d*h)
C=extra*(A+2*(h+d))+base*2*h
assert (R,C)==((812,829) if m==28 else (840,859))
assert all(len(D[name])==length for name,length in [('X',extra),('Y',extra),('Z',extra),('x',base),('y',base),('z',base)])
assert all(len(v)==length for name,length in [('X',A),('Y',h+d),('Z',h+d),('x',A),('y',d),('z',d)] for v in D[name])
assert all(0<=v<3 for name in ('X','Y','Z','x','y','z') for row in D[name] for v in row)

rows=[(i,j,k) for i in range(A) for j in range(h) for k in range(h+d)] + [
    (i,j,k) for i in range(A) for j in range(h,h+d) for k in range(h)]
assert len(rows)==R and len(set(rows))==R

# Rebuild tangent columns independently; each entry is 0, 1, or 2 in F_3.
columns=[[0]*R for _ in range(C)]
for row,(i,j,k) in enumerate(rows):
    for t in range(extra):
        off=t*(A+2*(h+d))
        columns[off+i][row]=D['Y'][t][j]*D['Z'][t][k]%3
        columns[off+A+j][row]=D['X'][t][i]*D['Z'][t][k]%3
        columns[off+A+h+d+k][row]=D['X'][t][i]*D['Y'][t][j]%3
    for t in range(base):
        off=extra*(A+2*(h+d))+t*2*h
        if j<h and k>=h:
            columns[off+j][row]=D['x'][t][i]*D['z'][t][k-h]%3
        if j>=h and k<h:
            columns[off+h+k][row]=D['x'][t][i]*D['y'][t][j-h]%3
assert len(columns)==C
ALL=(1<<R)-1
planes=[]
for col in columns:
    ones=sum(1<<i for i,v in enumerate(col) if v==1)
    twos=sum(1<<i for i,v in enumerate(col) if v==2)
    assert not (ones&twos)
    planes.append((ones,twos))

def plus(a,b):
    x1,x2=a; y1,y2=b
    x0=ALL^(x1|x2); y0=ALL^(y1|y2)
    return ((x0&y1)|(x1&y0)|(x2&y2),
            (x0&y2)|(x2&y0)|(x1&y1))

# First independently test the bitplane arithmetic exhaustively in F_3.
for x in range(3):
 for y in range(3):
    e=(1 if x==1 else 0,1 if x==2 else 0)
    f=(1 if y==1 else 0,1 if y==2 else 0)
    g=plus(e,f)
    assert g[0]&1 == int((x+y)%3==1)
    assert g[1]&1 == int((x+y)%3==2)

start=time.perf_counter()
assert len(D['Bcols'])==R
for ri,(a,b) in enumerate(D['Bcols']):
    b1,b2=int(a,16),int(b,16)
    assert b1&b2==0 and (b1|b2)>>C==0
    x=(0,0)
    while b1:
        bit=b1&-b1; j=bit.bit_length()-1; b1-=bit
        x=plus(x,planes[j])
    while b2:
        bit=b2&-b2; j=bit.bit_length()-1; b2-=bit
        a1,a2=planes[j]
        x=plus(x,(a2,a1))  # multiply by 2 modulo 3
    assert x==(1<<ri,0),f'right-inverse column {ri} failed'
print('OK: independent standard-library GF(3) border reconstruction')
print(f'OK: A({R}x{C}) B({C}x{R}) = I_{R} over GF(3), all {R} columns')
print('Elapsed (seconds):',round(time.perf_counter()-start,3))
