"""Exact conditional support branch-and-bound, no bound on a,e or actual primes.
Run: python branch_bound.py --limit 5000000 --budget 10
The initial mandatory support is inherited, not proved here.
"""
from fractions import Fraction as F
from math import isqrt,prod
from array import array
import argparse,json
P0={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191}

def run(N,budget):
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
    def f(p):return F(p+1,p)
    def claims(core):
        c={3:0}
        for p in core:
            for q,k in fac(p+1).items():
                if q in (2,5):continue
                if k!=1 or q in c or q not in core:return None
                c[q]=p
        return c
    assert all(spf[p]==p for p in P0)
    owned=claims(P0);assert owned is not None
    frontier=P0-owned.keys();base=prod(f(p) for p in P0);threshold=base/(2-base)
    nodes={};cs={};children={};leaves=[]
    for p in range(7,N+1,6):
        if spf[p]!=p or p in P0 or p<=threshold:continue
        ff=fac(p+1);ch=sorted(q for q in ff if q not in (2,5))
        if any(ff[q]!=1 or q in owned or (q not in frontier and q not in nodes) for q in ch):continue
        ex={p}
        for q in ch:
            if q in nodes:ex.update(nodes[q])
        if claims(P0|ex) is None or base*prod(f(q) for q in ex)>=2:continue
        nodes[p]=frozenset(ex);cs[p]=ch
        if ch:children.setdefault(ch[0],[]).append(p)
        else:leaves.append(p)
    v=0;power5=1;rec=F(0)
    while 2*power5<=N+1:
        u=1;power2=2
        while power2*power5<=N+1:power2*=2;u+=1
        if (u+v)%2==0:power2*=2
        rec+=F(4,3*power2*power5);v+=1;power5*=5
    # For remaining v, the first admissible u is 1 (v even) or 2 (v odd).
    rec+=F(25,24)*(F(4,3*(2 if v%2==0 else 4)*power5)+F(4,3*(4 if v%2==0 else 2)*power5*5))
    S=F(2*(N+2),N)*rec;assert S<1
    def unknown_parent(q):
        assert q%6==1
        k=max(1,(N+2+2*q-1)//(2*q));k+=(1-k)%3
        return 2*q*k-1
    def valuation(n,q):
        k=0
        while n%q==0:n//=q;k+=1
        return k
    # fixed pair constraints independently recomputed by the prior path algorithm,
    # not assumed here. Branching includes/excludes arbitrary extra primes.
    order=sorted(nodes);stats={'visited':0,'lower_closed':0,'upper_closed':0,'split':0,'unresolved':0}
    unresolved=[];closed_max=F(0);initial_upper=None;best_gap=None
    # Record exact upper bound on each state, or a proof of impossibility.
    def visit(core,alive,depth):
        nonlocal closed_max,initial_upper,best_gap
        stats['visited']+=1
        b=prod(f(p) for p in core)
        c=claims(core)
        if c is None or b>=2:
            stats['lower_closed']+=1;return
        # Filter by full downward closure, including its compatibility with core.
        alive={p for p in alive if p not in core and claims(core|nodes[p]) is not None and b*prod(f(q) for q in nodes[p]-core)<2}
        # If a candidate's required descendants are not available, remove it.
        alive={p for p in alive if nodes[p] <= core|alive}
        front=core-c.keys();dp={}
        a_sum=sum(valuation(p+1,2) for p in core)
        a_min=a_sum+(2-a_sum)%4
        e_min=max(41,1+sum(valuation(p+1,5) for p in core));e_min+=int(e_min%2==0)
        factor=(1+F(1,2**a_min))*(1+F(1,5**e_min))/(1-S)
        for q in sorted(alive|front,reverse=True):
            low=unknown_parent(q);u=F(low+1,low-1)
            for p in children.get(q,[]):
                if p in alive:u=max(u,f(p)*dp[p])
            dp[q]=u
        upper=b*prod(dp[q] for q in front)*prod(f(q)*dp[q] for q in leaves if q in alive)*factor
        if initial_upper is None:initial_upper=upper
        if upper<2:
            stats['upper_closed']+=1;closed_max=max(closed_max,upper);return
        if depth>=budget or not alive:
            stats['unresolved']+=1
            unresolved.append({'core_extra':sorted(core-P0),'available':sorted(alive),'upper':str(upper),'lower':str(b),'a_min':a_min,'e_min':e_min,'ordinary_odd_prime_count_min':len(core)})
            return
        # Choose smallest still undecided prime. Branches include its full closure
        # or exclude every possible prime forcing it.
        p=min(alive);stats['split']+=1
        visit(core|nodes[p],alive,depth+1)
        visit(core,{q for q in alive if p not in nodes[q]},depth+1)
    visit(set(P0),set(nodes),0)
    def dec(x,d=15):
        k=(x.numerator*10**d+x.denominator-1)//x.denominator
        return f'{k//10**d}.{k%10**d:0{d}d}'
    return {'N':N,'candidate_count':len(nodes),'tail_sum_exact':str(S),'tail_sum_upper':dec(S),'depth_limit':budget,**stats,'initial_upper':dec(initial_upper),'largest_closed_upper':dec(closed_max),'unresolved_max_upper':dec(max((F(u['upper']) for u in unresolved),default=F(0))),'conditional_branch_excluded':not unresolved,'a_min_survivors':min((u['a_min'] for u in unresolved),default=None),'e_min_survivors':min((u['e_min'] for u in unresolved),default=None),'prime_count_min_survivors':min((u['ordinary_odd_prime_count_min'] for u in unresolved),default=None),'unresolved_states':unresolved}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=5000000);p.add_argument('--budget',type=int,default=10);a=p.parse_args();print(json.dumps(run(a.limit,a.budget),indent=2))
