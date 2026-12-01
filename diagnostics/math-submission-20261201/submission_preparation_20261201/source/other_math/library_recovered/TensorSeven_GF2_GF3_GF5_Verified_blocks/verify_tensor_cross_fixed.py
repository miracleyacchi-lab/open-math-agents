#!/usr/bin/env python3
"""Independent exact check of the 7x2x2 CROSS GF(2) certificate embedded in the Lean source."""
from pathlib import Path
import re
s=Path(__file__).with_name('TensorSevenCross.fixed.lean').read_text(encoding='utf-8')

def arr(name):
 p=re.search(r'private def '+name+r' : Array ℕ := #\[(.*?)\]',s,re.S)
 if p is None:raise ValueError(name)
 return [int(v.strip(),0) for v in p.group(1).split(',') if v.strip()]

x1,x2,y,z,C,B=(arr(q) for q in ['x1Words','x2Words','yWords','zWords','columnWords','rightMasks'])
assert len(x1)==len(x2)==len(y)==len(z)==7
assert len(C)==len(B)==28
cols=[]
for t in range(7):
 for jj in range(2):
  word=0
  for i in range(7):
   for k in range(2):
    if (x2[t]>>i&1) and (z[t]>>k&1):word |= 1 << ((i*2+jj)*2+k)
  cols.append(word)
 for kk in range(2):
  word=0
  for i in range(7):
   for j in range(2):
    if (x1[t]>>i&1) and (y[t]>>j&1):word |= 1 << ((i*2+j)*2+kk)
  cols.append(word)
assert C==cols,'column matrix mismatch'
for i,mask in enumerate(B):
 value=0
 for j,col in enumerate(cols):
  if mask>>j&1:value ^= col
 assert value == (1<<i),f'bad right-inverse column {i}'
print('OK: 28x28 GF(2) CROSS matrix and all right-inverse identities (AB=I)')
