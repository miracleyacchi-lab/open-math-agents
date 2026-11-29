"""Exact local tangent certificate over GF(3) for 7x28x28 rank 90.
One long axis is split into two blocks of width 14 with 45 points per block.
This is one local specialization; common factors follow only by the
nonvanishing-polynomial argument, not by treating two independent witnesses
as the same factors. Research certificate, not a Lean proof.
"""
import random,json
from pathlib import Path

def factors(seed):
    rng=random.Random(seed)
    return [([rng.randrange(3) for _ in range(7)],
             [rng.randrange(3) for _ in range(14)] if t<45 else [],
             [rng.randrange(3) for _ in range(28)]) for t in range(90)]

def rows(points):
    for i in range(7):
        for j in range(14):
            for k in range(28):
                bits=[0,0,0]
                for t,(x,y,z) in enumerate(points):
                    bits[x[i]*z[k]%3] |= 1<<(14*t+j)
                    if t<45:
                        bits[y[j]*z[k]%3] |= 1<<(1260+7*t+i)
                        bits[x[i]*y[j]%3] |= 1<<(1575+28*t+k)
                yield bits[1],bits[2]

def add(a,b):
    x,y=a; u,v=b
    assert not (x&y or u&v)
    return ((x & ~(u|v)) | (u & ~(x|y)) | (y&v),
            (y & ~(u|v)) | (v & ~(x|y)) | (x&u))

def rank(rows):
    pivots={}
    for x,y in rows:
        while x|y:
            k=(x|y).bit_length()-1
            if y>>k&1: x,y=y,x
            if k in pivots:
                u,v=pivots[k]; x,y=add((x,y),(v,u))
            else: pivots[k]=(x,y); break
    return len(pivots)

def main():
    seed=20261140
    pts=factors(seed)
    a=list(rows(pts))
    assert len(a)==2744
    assert all(not x&y and (x|y).bit_length()<=2835 for x,y in a)
    r=rank(a)
    print("GF3_HALF_RANK",seed,r,flush=True)
    assert r==2744
    Path('seven28_half_gf3_certificate.json').write_text(json.dumps(
        {'seed':seed,'rows':2744,'cols':2835,'rank':r,'points':pts})+'\n')
if __name__=='__main__': main()
