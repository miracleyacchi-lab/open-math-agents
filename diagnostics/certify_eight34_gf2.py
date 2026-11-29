"""Exact GF(2) witness for 8x34x34, critical r=125.
A row rank computation, not a Lean proof. No floating-point arithmetic.
"""
import random
import json
from pathlib import Path
A=8; M=34; R=125; SEED=20261129

def factors(seed=SEED):
    rng=random.Random(seed)
    return [(x,rng.randrange(1,1<<M),rng.randrange(1,1<<M))
            for x in rng.sample(range(1,1<<A),R)]
def full_rows(f):
    stride=A+2*M
    rows=[0]*(A*M*M)
    for t,(x,y,z) in enumerate(f):
        for i in range(A):
            xi=(x>>i)&1
            for j in range(M):
                yj=(y>>j)&1
                for k in range(M):
                    zk=(z>>k)&1
                    mask=((yj&zk)<<i)|((xi&zk)<<(A+j))|((xi&yj)<<(A+M+k))
                    rows[(i*M+j)*M+k] |= mask << (t*stride)
    return rows
def rank(rows):
    piv={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i in piv: row ^= piv[i]
            else: piv[i]=row;break
    return len(piv)
def main():
    f=factors()
    assert R==(A*M*M+A+2*M-3)//(A+2*M-2)
    rows=full_rows(f); rr=rank(rows)
    assert rr==A*M*M
    print(f'EIGHT34_GF2_EXACT a={A} m={M} terms={R} rows={len(rows)} cols={R*(A+2*M)} rank={rr}',flush=True)
    Path('eight34_points.json').write_text(json.dumps(f)+'\n')
if __name__=='__main__': main()
