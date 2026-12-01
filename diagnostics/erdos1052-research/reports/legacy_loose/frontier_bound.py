"""Conditional odd-e 1951 branch global path bound, exact fractions.
Assumes the previously claimed 33-prime mandatory support (not re-proved here).
No primality oracle: smallest-prime-factor sieve certifies every tested integer.
"""
from fractions import Fraction as F
from math import isqrt, prod
from array import array
import argparse, json
P0={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191}

def main(N):
    assert N>=max(P0)+1
    spf=array('I',range(N+2))
    for p in range(2,isqrt(N+1)+1):
        if spf[p]==p:
            for i in range(p*p,N+2,p):
                if spf[i]==i: spf[i]=p
    def fac(n):
        f={}
        while n>1:
            q=spf[n];f[q]=f.get(q,0)+1;n//=q
        return f
    assert all(spf[p]==p for p in P0)
    owned={3} # 3 occurs in 5^e+1 for odd e
    for p in P0:
        for q,k in fac(p+1).items():
            if q in (2,5):continue
            assert q in P0 and q not in owned and k==1
            owned.add(q)
    frontier=P0-owned
    base=prod(F(p+1,p) for p in P0)
    min_p=base/(2-base)
    # Extra p must exceed min_p because the 2 and 5 contributions exceed 1.
    # For each p retain its full extra downward closure and all child incidences.
    # A repeated ordinary child anywhere in that closure is impossible.
    nodes={}; children={}; leaves=[]; immediate={}
    rejected=0
    for p in range(7,N+1,6):
        if spf[p]!=p or p in P0 or p<=min_p:continue
        ff=fac(p+1); cs=sorted(q for q in ff if q not in (2,5))
        if any(ff[q]!=1 or q in owned or (q not in frontier and q not in nodes) for q in cs):
            rejected+=1;continue
        extra={p}; claims=set(cs); ok=True
        for q in cs:
            if q in frontier:continue
            ex,cl=nodes[q]
            if claims & cl or extra & ex:ok=False;break
            claims.update(cl);extra.update(ex)
        if not ok or base*prod(F(q+1,q) for q in extra)>=2:
            rejected+=1;continue
        nodes[p]=(extra,claims); immediate[p]=set(cs)
        if cs:children.setdefault(cs[0],[]).append(p)
        else:leaves.append(p)
    # Extra-path continuation bound excluding endpoint q. For unknown p>N,
    # telescoping gives (p+1)/(p-1), monotone decreasing in p.
    best={}
    for q in sorted(set(nodes)|frontier,reverse=True):
        low=max(N+1,2*q-1)
        b=F(low+1,low-1)
        for p in children.get(q,[]):
            b=max(b,F(p+1,p)*best[p])
        best[q]=b
    # Unseen smooth leaves have q=2^u*5^v-1>N. For m=q+1>N+1,
    # 2/(m-2) <= (2*(N+2)/N)/m. Sum the reciprocal geometric tail exactly.
    v=0; power5=1; rec=F(0)
    while 2*power5<=N+1:
        power2=2
        while power2*power5<=N+1:power2*=2
        rec+=F(2,power2*power5)
        v+=1;power5*=5
    rec+=F(5,4*power5) # sum over u>=1, v>=v0
    S=F(2*(N+2),N)*rec
    assert S<1
    # product (1+x) <= 1/(1-sum x) for nonnegative x and sum <1
    finite=base*prod(best[q] for q in frontier)*prod(F(q+1,q)*best[q] for q in leaves)
    upper=finite/(1-S)
    def upper_decimal(x,d=15):
        k=(x.numerator*10**d+x.denominator-1)//x.denominator
        return f'{k//10**d}.{k%10**d:0{d}d}'
    result=dict(N=N,mandatory_count=len(P0),frontier=sorted(frontier),minimum_extra_prime_strictly_greater_than=str(min_p),minimum_extra_prime_floor=min_p.numerator//min_p.denominator,admissible_extra_primes=len(nodes),rejected=rejected,extra_leaves=leaves,finite_upper=upper_decimal(finite),tail_sum_upper=upper_decimal(S),odd_support_upper=upper_decimal(upper),strictly_below_two=upper<2,frontier_continuations={str(q):upper_decimal(best[q]) for q in sorted(frontier)})
    # Include 2 and 5 contributions with a>=98 and e>=41.
    full=upper*(1+F(1,2**98))*(1+F(1,5**41))
    result.update(full_upper=upper_decimal(full),full_strictly_below_two=full<2)
    # Exact maximum over relaxed finite support: incompatibility means two
    # different factors p+1 claim the same ordinary odd prime. Closure
    # is deliberately dropped here, so this is an upper bound.
    C=F(N+2,N)
    weights={p:F(p+1,p)*C**(1-len(immediate[p])) for p in nodes}
    positive={p for p,w in weights.items() if w>1}
    adj={p:{q for q in positive if q!=p and immediate[p]&immediate[q]} for p in positive}
    from functools import lru_cache
    @lru_cache(None)
    def mwis(vertices):
        if not vertices:return F(1),()
        v=set(vertices); start=min(v); comp={start}; queue=[start]
        while queue:
            for q in adj[queue.pop()]&v-comp:comp.add(q);queue.append(q)
        if comp!=v:
            x,a=mwis(tuple(sorted(comp)));y,b=mwis(tuple(sorted(v-comp)));return x*y,a+b
        p=max(v,key=lambda q:(len(adj[q]&v),q))
        if not adj[p]&v:
            return prod(weights[q] for q in v),tuple(sorted(v))
        x,a=mwis(tuple(sorted(v-{p})));y,b=mwis(tuple(sorted(v-{p}-adj[p])));y*=weights[p]
        return (y,b+(p,)) if y>x else (x,a)
    opt,chosen=mwis(tuple(sorted(positive)))
    optfull=base*C**len(frontier)*opt/(1-S)*(1+F(1,2**98))*(1+F(1,5**41))
    result.update(conflict_graph_vertices=len(positive),conflict_graph_edges=sum(map(len,adj.values()))//2,relaxed_selected=sorted(chosen),relaxed_exact_full_upper=upper_decimal(optfull),relaxed_strictly_below_two=optfull<2,mwis_states=mwis.cache_info().currsize)
    # Search exact absence certificates for pairs of small candidate primes.
    # This only uses the path relaxation, not the independent-set result.
    def absent_upper(forbidden):
        alive={p for p,(ex,cl) in nodes.items() if not ex & forbidden}
        dp={}
        for q in sorted(alive|frontier,reverse=True):
            low=max(N+1,2*q-1)
            b=F(low+1,low-1)
            for p in children.get(q,[]):
                if p in alive:b=max(b,F(p+1,p)*dp[p])
            dp[q]=b
        return base*prod(dp[q] for q in frontier)*prod(F(q+1,q)*dp[q] for q in leaves if q in alive)/(1-S)*(1+F(1,2**98))*(1+F(1,5**41))
    from itertools import combinations
    small=sorted(p for p in nodes if p<=100000)
    singles=[(p,upper_decimal(x)) for p in small if (x:=absent_upper({p}))<2]
    pairs=[(p,q,upper_decimal(x)) for p,q in combinations(small,2) if (x:=absent_upper({p,q}))<2]
    result.update(single_absence_certificates=singles,pair_absence_certificates=pairs,small_candidates=small)
    print(json.dumps(result,indent=2))
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=1000000);a=p.parse_args();main(a.limit)
