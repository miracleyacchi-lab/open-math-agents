"""Exact standalone verification of the W<=16 charged-half classification.
Python 3 + C++17 (CXX or g++). No probable-prime acceptance.
"""
from fractions import Fraction
from math import isqrt, prod
from collections import Counter
import json, os, subprocess, tempfile
from pathlib import Path

ROWS = [(2,9,19),(3,16,31),(4,26,499),(5,32,79),(6,40,23),(7,47,7339),
        (8,50,341071),(9,54,1831471),(10,73,7926211),(11,74,47289871),
        (12,79,47659907),(13,90,230017759),(14,96,380678659),
        (15,102,23808212791),(16,110,123945023327)]
CPP = r'''
#include <cstdint>
#include <iostream>
#include <cassert>
#include <algorithm>
using U=uint64_t;
struct Check {
 U D, limit, nodes=0, ends=0, longest=0;
 bool bad(U x) const {U m=x%5;return x%2==0&&x%3!=((m==1||m==4)?1:2);}
 U next(U x) const {return x>=D-x?x-(D-x):x+x;}
 void verify(U first,U step,U count,U age){
   if(!count)return;
   ++nodes;
   assert(first>0&&first+(count-1)*step<D&&first%5&&step%30==0);
   if(bad(first))return;
   assert(age+1<limit);
   if(count<=24){
     for(U j=0;j<count;j++){
       U y=first+j*step,len=age;
       while(!bad(y)){assert(++len<limit);y=next(y);}
       longest=std::max(longest,len);++ends;
     }
     return;
   }
   U middle=(D+1)/2;
   U left=first>=middle?0:std::min(count,(middle-first+step-1)/step);
   if(left)verify(2*first,2*step,left,age+1);
   if(left<count)verify(2*(first+left*step)-D,2*step,count-left,age+1);
 }
 void run(int T,U witness){
   for(U x=1;x<=30&&x<D;x++)if(x%5)verify(x,30,1+(D-1-x)/30,0);
   U n=0,y=witness;
   while(!bad(y)){++n;y=next(y);assert(n<limit);}
   assert(n+1==limit&&longest+1==limit);
   std::cout<<T<<' '<<D<<' '<<limit<<' '<<longest<<' '<<nodes<<' '<<ends<<'\n';
 }
};
int main(){int T;U D,g,x;while(std::cin>>T>>D>>g>>x){U d=1;for(int i=0;i<T;i++)d*=5;assert(d==D&&x>0&&x<D&&x%5);Check c{D,g};c.run(T,x);}}
'''

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def main():
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp); (p/'check.cpp').write_text(CPP)
        exe=p/('check.exe' if os.name=='nt' else 'check')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',str(p/'check.cpp'),'-o',str(exe)],check=True)
        inp=''.join(f'{T} {5**T} {g} {x}\n' for T,g,x in ROWS)
        out=subprocess.check_output([str(exe)],input=inp.encode())
    rows=[list(map(int,line.split())) for line in out.splitlines()]
    assert [r[:3] for r in rows]==[[T,5**T,g] for T,g,x in ROWS]
    for T,D,g,l,n,c in rows:
        assert l==g-1 and D==5**T
        P=4*D//5
        assert pow(2,P,D)==1 and pow(2,P//2,D)!=1 and pow(2,P//5,D)!=1
    Wmax=16; K=(2*5**Wmax).bit_length()
    cap=2*(K+20+sum(g-1 for T,g,x in ROWS))-1
    small=[r for r in range(3,20000,2) if prime(r)]
    counts=Counter(); vertices=0; survivors=[]
    for s in range(7,cap+1,2):
        if s%5==0:continue
        m=(s-1)//2; halves=[2**s+eps*2**(m+1)+1 for eps in (-1,1)]
        charged=[z for z in halves if z%5==0]; assert len(charged)==1 and charged[0]%25
        p=charged[0]//5; W=1; chain=[]
        while p>1:
            vertices+=1;chain.append(p)
            if p%3!=1:counts['mod3']+=1;break
            assert p%2 and p not in (2,5)
            r=next((r for r in small if r<p and p%r==0),None)
            if r is not None:
                assert 1<r<p and p%r==0;counts['composite']+=1;break
            q=p+1; h=(q&-q).bit_length()-1; q//=2**h
            while q%5==0:q//=5;W+=1
            if W>Wmax:counts['over_budget']+=1;break
            p=q
        else:
            # Fail closed before attempting an impractically large trial division.
            assert all(v<=1000000 and prime(v) for v in chain)
            counts['local_prime_chain']+=1;survivors.append((s,W,chain))
    assert survivors==[(11,3,[397,199])]
    data={397:(1,0,[199]),199:(3,2,[]),2113:(1,0,[7,151]),7:(3,0,[]),151:(3,0,[19]),19:(2,1,[])}
    children=[q for h,t,cs in data.values() for q in cs]
    assert len(set(children))==len(children) and set(children)<=set(data)
    roots=set(data)-set(children)
    assert 5*prod(roots)==2**22+1
    for p,(h,t,cs) in data.items():
        assert prime(p) and p+1==2**h*5**t*prod(cs) and all(q<p for q in cs)
    X=1+sum(t for h,t,cs in data.values());Y=22-sum(h for h,t,cs in data.values())
    upper=Fraction(4,3)*prod(1+Fraction(1,p) for p in range(31,31+6*(Y-2),6))
    lower=Fraction(2**(Y+1)*125,5**X*126)
    assert (X,Y)==(4,9) and upper<lower
    print(json.dumps(dict(status='EVEN_RUN_GAP_STANDALONE_ACCEPTED',periods=rows,s_cap=cap,candidates=sum(counts.values()),chain_vertices=vertices,counts=counts,local_survivors=survivors,global_survivors=[],X=X,Y=Y,upper=str(upper),lower=str(lower)),indent=2,sort_keys=True))

if __name__=='__main__':main()
