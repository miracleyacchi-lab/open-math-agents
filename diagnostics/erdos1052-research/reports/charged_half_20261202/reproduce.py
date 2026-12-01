"""Standalone exact reproduction of the charged-half W<=12 classification.
Requires Python 3.8+ and a C++17 compiler named c++ (or set CXX).
Uses only explicit divisors and trial division for the surviving prime chain.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
import json, os, subprocess, tempfile
from pathlib import Path

CPP = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
int main(int argc,char**) {
    using U=std::uint64_t;
    U D=5;
    for(int T=2;T<=12;++T){
        D*=5; U P=4*(D/5), x=1, first=P, last=0, c=0, g=0;
        for(U i=0;i<P;++i){
            U r=x%5;
            if(x%2==0 && x%3!=((r==1||r==4)?1:2)){
                if(first==P)first=i;else g=std::max(g,i-last);
                last=i;++c;
            }
            if(argc>1)x=(x+(x%2)*D)/2;
            else {x*=2;if(x>=D)x-=D;}
            assert(x!=1||i+1==P);
        }
        assert(x==1&&c>0);
        std::cout<<T<<' '<<D<<' '<<P<<' '<<c<<' '<<std::max(g,first+P-last)<<'\n';
    }
}
'''

def main():
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp); (p/'periods.cpp').write_text(CPP)
        exe=p/('periods.exe' if os.name=='nt' else 'periods')
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(p/'periods.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([str(exe)])
        assert out==subprocess.check_output([str(exe),'reverse'])
    rows=[list(map(int,r.split())) for r in out.splitlines()]
    assert [r[0] for r in rows]==list(range(2,13))
    for T,D,P,c,g in rows:
        assert D==5**T and P==4*5**(T-1) and c>0 and 0<g<=P
        assert pow(2,P,D)==1 and pow(2,P//2,D)!=1 and pow(2,P//5,D)!=1
    Wmax=12; K=(2*5**Wmax).bit_length()
    cap=2*(K+20+sum(r[-1]-1 for r in rows))-1
    primes=[r for r in range(3,20000,2) if all(r%d for d in range(2,isqrt(r)+1))]
    counts=Counter(); vertices=0; survivors=[]
    for s in range(7,cap+1,2):
        if s%5==0:continue
        m=(s-1)//2; halves=[2**s+eps*2**(m+1)+1 for eps in (-1,1)]
        ch=[z for z in halves if z%5==0]; assert len(ch)==1 and ch[0]%25
        p=ch[0]//5; W=1; chain=[]
        while p>1:
            vertices+=1;chain.append(p)
            if p%3!=1:counts['mod3']+=1;break
            assert p%2 and p not in (2,5)
            r=next((r for r in primes if r<p and p%r==0),None)
            if r is not None:
                assert 1<r<p and p%r==0
                counts['composite']+=1;break
            q=p+1
            while q%2==0:q//=2
            while q%5==0:q//=5;W+=1
            if W>Wmax:counts['over_budget']+=1;break
            p=q
        else:
            assert all(all(v%d for d in range(2,isqrt(v)+1)) for v in chain)
            counts['local_prime_chain']+=1;survivors.append((s,W,chain))
    assert survivors==[(11,3,[397,199])]
    assert 2**22+1==5*397*2113
    data={397:(1,0,[199]),199:(3,2,[]),2113:(1,0,[7,151]),7:(3,0,[]),151:(3,0,[19]),19:(2,1,[])}
    for p,(h,t,cs) in data.items():
        assert p+1==2**h*5**t*prod(cs) and all(p%d for d in range(2,isqrt(p)+1))
    X=1+sum(t for h,t,cs in data.values());Y=22-sum(h for h,t,cs in data.values())
    upper=Fraction(4,3)*prod(1+Fraction(1,p) for p in range(31,31+6*(Y-2),6))
    lower=Fraction(2**(Y+1),5**X)*Fraction(125,126)
    assert upper<lower
    print(json.dumps(dict(status='CHARGED_HALF_STANDALONE_REPRODUCED',periods=rows,period_residues_each_direction=sum(r[2] for r in rows),s_cap=cap,candidates=sum(counts.values()),chain_vertices=vertices,counts=counts,local_survivors=survivors,global_survivors=[],X=X,Y=Y,upper=str(upper),lower=str(lower)),indent=2,sort_keys=True))

if __name__=='__main__':main()
