#!/usr/bin/env python3
"""Fast deterministic pure-standard-library exact GF(2) audit of 25 formats."""
import json
from pathlib import Path
DATA=Path(__file__).with_name('finite_certificates_8_to_32.json')
def rank(m,pts):
    a=8;step=a+2*m;rows=[0]*(a*m*m)
    for t,(x,y,z) in enumerate(pts):
        off=t*step
        for i in range(a):
            xi=x>>i&1
            for j in range(m):
                yj=y>>j&1;xy=xi&yj;start=(i*m+j)*m
                for k in range(m):
                    zk=z>>k&1
                    mask=(((yj&zk)<<i)|((xi&zk)<<(a+j))|(xy<<(a+m+k)))
                    if mask:rows[start+k]|=mask<<off
    piv={}
    for word in rows:
        while word:
            col=word.bit_length()-1
            old=piv.get(col)
            if old is None:piv[col]=word;break
            word^=old
    return len(piv)
data=json.loads(DATA.read_text())
assert [z['m'] for z in data['records']]==list(range(8,33))
for z in data['records']:
    m=z['m'];n=8*m*m;r=(n+8+2*m-3)//(8+2*m-2)
    assert len(z['factors'])==r==z['r']
    assert all(0<x<256 and 0<y<1<<m and 0<w<1<<m for x,y,w in z['factors'])
    q=rank(m,z['factors'])
    assert q==z['rank']==n,(m,q)
    print('A8_GF2_FULL_RANK',m,q,'of',n,'terms',r,flush=True)
print('ALL_25_EXPLICIT_A8_CERTIFICATES_EXACT_VERIFIED',flush=True)
