#!/usr/bin/env python3
"""Independent GF(2) audit for 8xmxm at m=28..32.
Reconstruct rows in (k,j,i) order; exact rightmost-bit elimination.
"""
import json
from pathlib import Path
data=json.loads(Path(__file__).with_name('finite_certificates_8_to_32.json').read_text())
checked=0
for item in data['records']:
    m=item['m']
    if m<28:continue
    pts=item['factors'];stride=8+2*m
    piv={}
    for k in range(m):
        for j in range(m):
            for i in range(8):
                word=0
                for t,(x,y,z) in enumerate(pts):
                    off=t*stride
                    if (y>>j&1) and (z>>k&1):word|=1<<(off+i)
                    if (x>>i&1) and (z>>k&1):word|=1<<(off+8+j)
                    if (x>>i&1) and (y>>j&1):word|=1<<(off+8+m+k)
                while word:
                    key=word.bit_length()-1
                    prev=piv.get(key)
                    if prev is None:piv[key]=word;break
                    word^=prev
    assert len(piv)==8*m*m==item['rank'],(m,len(piv))
    checked+=1
    print('INDEPENDENT_MSB_KJI',m,'rank',len(piv),flush=True)
assert checked==5
print('FIVE_LARGE_WIDTHS_28_32_VERIFIED',flush=True)
