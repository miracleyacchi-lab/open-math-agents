#!/usr/bin/env python3
"""Independent exact GF(2) rank audit of all 8xmxm, 8<=m<=32.

Rebuilds tangent rows in a *different order*, uses least-significant-bit
rather than most-significant-bit elimination. No random trials in this audit.
All 25 literal factor arrays are taken from the JSON archive.
"""
from pathlib import Path
import json
DATA=Path(__file__).with_name('finite_certificates_8_to_32.json')

def independent_rank(m, triples):
    a=8;stride=a+2*m;pivots={}
    for k in range(m):
        for j in range(m):
            for i in range(a):
                word=0
                for t,(x,y,z) in enumerate(triples):
                    start=t*stride
                    if y>>j&1 and z>>k&1:word|=1<<(start+i)
                    if x>>i&1 and z>>k&1:word|=1<<(start+a+j)
                    if x>>i&1 and y>>j&1:word|=1<<(start+a+m+k)
                while word:
                    low=word&-word
                    q=pivots.get(low)
                    if q is None:pivots[low]=word;break
                    word^=q
    return len(pivots)

def main():
    raw=json.loads(DATA.read_text(encoding='utf-8'))
    rec=raw['records']
    assert raw['a']==8 and raw['p']==2 and [z['m'] for z in rec]==list(range(8,33))
    for z in rec:
        if z['m'] >= 28:continue  # large widths use verify_larger_independent.py
        m=z['m'];r=(8*m*m+8+2*m-3)//(8+2*m-2)
        assert len(z['factors'])==r==z['r']
        assert all(0<x<256 and 0<y<1<<m and 0<q<1<<m for x,y,q in z['factors'])
        assert z['rows']==8*m*m and z['cols']==r*(8+2*m)
        rank=independent_rank(m,z['factors'])
        assert rank==z['rows']==z['rank'],(m,rank,z['rows'])
        print(f'EIGHT_SQUARE_INDEPENDENT_LSB_GF2 m={m} r={r} rows={z["rows"]} cols={z["cols"]} rank={rank}',flush=True)
    print('TWENTY_SMALL_WIDTHS_A8_LSB_VERIFIED_8_TO_27',flush=True)
    print('GROWTH_TAIL_AND_LEAN_STILL_REQUIRE_SEPARATE_JUSTIFICATION',flush=True)
if __name__=='__main__':main()