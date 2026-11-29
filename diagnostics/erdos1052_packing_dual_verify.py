"""Conditional odd-e/1951 packing audit; exact certificate verification.
No bound on actual prime sizes or exponents. Previous modular-tail module required.
Local generator and verifier were run with byte-identical results.
This repository version embeds the exact certificate; no SciPy required.
"""
import json
from fractions import Fraction as F
from math import prod,isqrt
from array import array
from functools import lru_cache
from erdos1052_modular_tail_bound import P0,run,primes_to,log_interval
N=5_000_000; M=100_000_000; H=10**18

def model():
    j=run(N,0); P=j['candidates']; old={int(q):p for q,p in j['unknown_parent_minima'].items()}; Q=set(old)
    K=(M+1)//(2*min(Q)); sp=array('I',range(K+1))
    for d in range(2,isqrt(K)+1):
        if sp[d]==d:
            for i in range(d*d,K+1,d):
                if sp[i]==i:sp[i]=d
    @lru_cache(None)
    def fac(k):
        out={};orig=k
        if k>K:
            for r in primes_to(isqrt(k)):
                if r*r>k:break
                while k%r==0:out[r]=out.get(r,0)+1;k//=r
            if k>1:out[k]=1
        else:
            while k>1:
                r=sp[k];out[r]=out.get(r,0)+1;k//=r
        assert prod(r**v for r,v in out.items())==orig
        return out
    owned={3}|{q for p in P0 for q in fac(p+1) if q not in (2,5)}
    frontier=P0-owned;small=primes_to(isqrt(M)); L={};tries=pt=0
    for q in sorted(Q):
        k=max(1,(N+2+2*q-1)//(2*q));k+=(1-k)%3
        while 2*q*k-1<=M:
            tries+=1
            if all(r in (2,5) or (r>q and v==1 and r%3==1 and r not in owned and (r>N or r in Q)) for r,v in fac(k).items()):
                p=2*q*k-1;pt+=1
                if all(p%d for d in small if d*d<=p):break
            k+=3
        p=2*q*k-1
        L[q]=max(old[q],p if p<=M else max(M+1,2*q-1))
    t={q:F(p+1,p-1) for q,p in L.items()}; ch={p:set(fac(p+1))-{2,5} for p in P};B=prod(F(p+1,p) for p in P0)
    T=F(j['tail']['tail_exact']); base=B*prod(t[q] for q in frontier)/(1-T)*(1+F(1,2**98))*(1+F(1,5**41)); w=[F(p+1,p)*t[p]/prod(t[q] for q in ch[p]) for p in P]
    ix={p:i for i,p in enumerate(P)};rows=[];rhs=[];labels=[]
    def add(label,row,b):labels.append(label);rows.append([F(x) for x in row]);rhs.append(F(b))
    for q in sorted(Q):
        row=[int(q in ch[p]) for p in P]
        if sum(row)>1:add(f'owner:{q}',row,1)
    for p in P:
        for q in sorted(ch[p]&set(P)):
            row=[0]*len(P);row[ix[p]]=1;row[ix[q]]=-1;add(f'closure:{p}:{q}',row,0)
    for i,p in enumerate(P):add(f'upper:{p}',[int(i==k) for k in range(len(P))],1)
    upper=[F(log_interval(v)[1],H) for v in w];need=F(log_interval(2/base)[0],H)
    add('abundance',[-u for u in upper],-need)
    costs={'two':[fac(p+1).get(2,0) for p in P],'count':[1]*len(P)}
    return locals()

def exact_check(d,kind,certificate):
    P,rows,rhs,labels,costs=(d[k] for k in ('P','rows','rhs','labels','costs'))
    assert set(certificate)<=set(labels)
    y=[F(certificate.get(label,'0')) for label in labels];assert all(v>=0 for v in y)
    c=costs[kind];res=[c[i]+sum(yj*row[i] for yj,row in zip(y,rows)) for i in range(len(P))];assert min(res)>=0
    return -sum(a*b for a,b in zip(y,rhs))

def audit(d,certs):
    bounds={k:exact_check(d,k,v) for k,v in certs.items()}
    assert bounds['two']>52 and bounds['count']>15
    ss=[12703,12799,15607,15991,16381,20023,20479,24979,31249,31981,40903,41149,49957,49999,62497,160183,635149]
    xx=[int(p in ss) for p in d['P']]; assert set(ss)<=set(d['P'])
    assert all(sum(a*b for a,b in zip(row,xx))<=b for row,b in zip(d['rows'],d['rhs']))
    actual=d['B']*prod(F(p+1,p) for p in ss); upper=d['base']*prod(w for w,x in zip(d['w'],xx) if x)
    weight=98+sum(c*x for c,x in zip(d['costs']['two'],xx)); amin=weight+(2-weight)%4
    upper*= (1+F(1,2**amin))/(1+F(1,2**98))
    assert actual<2<upper
    return {'N':N,'M':M,'candidate_count':len(d['P']),'frontier_count':len(d['Q']),'minima_tests':d['tries'],'exact_prime_tests':d['pt'],'improved_minima':sum(d['L'][q]>d['old'][q] for q in d['Q']),'minima':d['L'],'constraints':len(d['rows']),'certificates':certs,'exact_lower_bounds':{k:str(v) for k,v in bounds.items()},'lower_bounds_approx':{k:float(v) for k,v in bounds.items()},'conditional_a_min':154,'conditional_ordinary_primes_min':49,'witness':{'additional_primes':ss,'finite_ratio':str(actual),'majorant':str(upper),'finite_ratio_approx':float(actual),'majorant_approx':float(upper),'minimum_a':amin,'is_actual_solution':False}}

CERTIFICATES = {
  "two": {
    "owner:397": "203941781347/125000000000",
    "owner:823": "1673679102597/1000000000000",
    "owner:1951": "7631018545303/1000000000000",
    "owner:1999": "11872295331/1600000000",
    "owner:2503": "260036138407/125000000000",
    "owner:5113": "2454914225909/1000000000000",
    "owner:8191": "18932699169/62500000000",
    "closure:102397:51199": "718067955991/200000000000",
    "closure:204517:102259": "716395489729/1000000000000",
    "closure:204793:102397": "107476726417/125000000000",
    "upper:12703": "4619997404783/200000000000",
    "upper:12799": "20655455903001/1000000000000",
    "upper:15607": "13578187135667/1000000000000",
    "upper:15991": "13169820522809/1000000000000",
    "upper:16381": "21871648047539/1000000000000",
    "upper:20023": "13841438704279/1000000000000",
    "upper:20479": "6534387998931/1000000000000",
    "upper:24979": "13091156965447/1000000000000",
    "upper:31249": "11147048947167/1000000000000",
    "upper:31981": "10870209784519/1000000000000",
    "upper:40903": "3702141531829/1000000000000",
    "upper:41149": "1613434781843/250000000000",
    "upper:49957": "3288904019419/500000000000",
    "upper:49999": "3587311930101/1000000000000",
    "upper:62497": "2526071427059/500000000000",
    "abundance": "189491411903/500000000000"
  },
  "count": {
    "owner:1951": "295670126883/500000000000",
    "owner:1999": "69563000431/125000000000",
    "upper:12703": "391256105339/100000000000",
    "upper:12799": "3899992716269/1000000000000",
    "upper:15607": "2408764546221/1000000000000",
    "upper:15991": "2341289831447/1000000000000",
    "upper:16381": "2829151391969/1000000000000",
    "upper:20023": "1063225477953/500000000000",
    "upper:20479": "2062450514749/1000000000000",
    "upper:24979": "746761463601/500000000000",
    "upper:31249": "503532900657/500000000000",
    "upper:31981": "961323463547/1000000000000",
    "upper:40903": "513027034963/1000000000000",
    "upper:41149": "20325200181/40000000000",
    "upper:49957": "126043388391/500000000000",
    "upper:49999": "126828555851/500000000000",
    "upper:51199": "224303589431/1000000000000",
    "abundance": "62619609771/1000000000000"
  }
}
if __name__=='__main__':
    print(json.dumps(audit(model(),CERTIFICATES),indent=2))
