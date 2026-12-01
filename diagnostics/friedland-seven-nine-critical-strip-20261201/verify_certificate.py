#!/usr/bin/env python3
"""Exact dependency-free GF(3) tangent rank audit of 7x9xc, c=26..47.
Reads literal base-three factors from certificates.json. This is finite
mathematical arithmetic, NOT formal Lean kernel verification.
"""
import json
from pathlib import Path

def add3(a1,a2,b1,b2):
 a0=~(a1|a2);b0=~(b1|b2)
 return (a1&b0)|(a0&b1)|(a2&b2),(a2&b0)|(a0&b2)|(a1&b1)

def rank(factors,c):
 a,b=7,9;stride=a+b+c
 X=[[x//3**i%3 for i in range(a)] for x,y,z in factors]
 Y=[[y//3**j%3 for j in range(b)] for x,y,z in factors]
 Z=[[z//3**k%3 for k in range(c)] for x,y,z in factors]
 pivots={}
 for k in range(c):
  for j in range(b):
   for i in range(a):
    one=two=0
    for t in range(len(factors)):
     off=t*stride
     for col,v in ((off+i,Y[t][j]*Z[t][k]%3),
                   (off+a+j,X[t][i]*Z[t][k]%3),
                   (off+a+b+k,X[t][i]*Y[t][j]%3)):
      if v==1:one|=1<<col
      elif v==2:two|=1<<col
    while one|two:
     pivot=(one|two).bit_length()-1
     if pivot not in pivots:
      if two>>pivot&1:one,two=two,one
      pivots[pivot]=(one,two)
      break
     v1,v2=pivots[pivot]
     if one>>pivot&1:one,two=add3(one,two,v2,v1)
     else:one,two=add3(one,two,v1,v2)
 return len(pivots)

def main():
 path=Path(__file__).with_name('certificates.json')
 records=json.loads(path.read_text(encoding='utf-8'))['records']
 assert [r['c'] for r in records]==list(range(26,48))
 for d in records:
  c=d['c'];f=d['factors'];r=(63*c+c+13)//(c+14)
  assert len(f)==r==d['r']
  assert all(0<=x<3**7 and 0<=y<3**9 and 0<=z<3**c for x,y,z in f)
  rank_actual=rank(f,c)
  assert rank_actual==d['rows']==63*c,(c,rank_actual)
  assert r*(16+c)==d['cols']
  print('FULL_GF3_TANGENT',f'7x9x{c}',f'rank={rank_actual}',
        f'cols={d["cols"]}',f'points={r}',flush=True)
 print('ALL_TWENTY_TWO_FINITE_CERTIFICATES_VERIFIED',flush=True)
 print('NOT_A_LEAN_PROOF_OR_ALL_FORMAT_CONJECTURE',flush=True)

if __name__=='__main__':main()
