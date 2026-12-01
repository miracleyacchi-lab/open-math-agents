#!/usr/bin/env python3
"""Exact independent GF(11) Cross(8,2,8) certificate."""
import json
from pathlib import Path
D=json.loads(Path(__file__).with_name('cross8_2_8_gf11.json').read_text())
p=D['prime'];a=D['a'];h=D['h'];extra=D['extra']
assert (p,a,h,extra)==(11,8,2,8)
A=[]
for i in range(a):
 for j in range(h):
  for k in range(h):
   row=[]
   for t in range(extra):
    row.extend([(D['X2'][t][i]*D['Z'][t][k] if q==j else 0)%p for q in range(h)])
    row.extend([(D['X1'][t][i]*D['Y'][t][j] if q==k else 0)%p for q in range(h)])
   A.append(row)
r=0;cols=len(A[0])
for col in range(cols):
 if r==len(A):break
 pivot=next((q for q in range(r,len(A)) if A[q][col]),None)
 if pivot is None:continue
 A[r],A[pivot]=A[pivot],A[r]
 v=pow(A[r][col],-1,p)
 for j in range(col,cols):A[r][j]=A[r][j]*v%p
 for q in range(r+1,len(A)):
  d=A[q][col]
  if d:
   for j in range(col,cols):A[q][j]=(A[q][j]-d*A[r][j])%p
 r+=1
assert r==len(A)==32==D['rank']
print('CROSS_8_2_8_GF11_EXACT_32x32_FULL_RANK',flush=True)
