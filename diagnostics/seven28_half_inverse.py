"""GF(3) right inverse from exact packed row elimination; direct product check."""
from seven28_half_gf3 import factors,rows,add
from pathlib import Path
import json
M,N=2744,2835
MASK=(1<<N)-1

def inverse(a):
    p={}
    for i,(x,y) in enumerate(a):
        x |= 1<<(N+i)
        while (x|y)&MASK:
            k=((x|y)&MASK).bit_length()-1
            if y>>k&1:x,y=y,x
            if k not in p:
                p[k]=(x,y);break
            u,v=p[k];x,y=add((x,y),(v,u))
        else: raise ValueError('not full row rank')
    assert len(p)==M
    keys=sorted(p)
    for k in keys:
        x,y=p[k]
        for j in keys:
            if j<=k:continue
            u,v=p[j]
            if u>>k&1:p[j]=add((u,v),(y,x))
            elif v>>k&1:p[j]=add((u,v),(x,y))
    pmask=sum(1<<k for k in p)
    assert all((x&pmask)==1<<k and not(y&pmask) for k,(x,y) in p.items())
    return [(p[k][0]>>N,p[k][1]>>N) if k in p else (0,0) for k in range(N)]

def verify(a,b):
    for i,(x,y) in enumerate(a):
        s=(0,0)
        while x:
            bit=x&-x;k=bit.bit_length()-1;x^=bit;s=add(s,b[k])
        while y:
            bit=y&-y;k=bit.bit_length()-1;y^=bit;u,v=b[k];s=add(s,(v,u))
        assert s==(1<<i,0),i

def main():
    a=list(rows(factors(20261140)));b=inverse(a);verify(a,b)
    Path('seven28_half_inverse.json').write_text(json.dumps({'p':3,'rows':M,'cols':N,'inverse_bitplanes_hex':[[hex(x),hex(y)] for x,y in b]})+'\n')
    print('GF3_HALF_RIGHT_INVERSE_EXACT',M,N,M*M,flush=True)
if __name__=='__main__':main()
