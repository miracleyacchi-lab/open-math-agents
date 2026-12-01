import json,random
from collections import Counter
from math import gcd,prod
from valuation_merge import *
rng=random.Random(202612021052)
counts=Counter();maxstates=0;maxcand=0
# For synthetic exact source equations, independently check equality directly,
# then the valuation-unit product bound. Some coefficients are large by design.
for b,C in ((2,5),(2,3),(5,2),(5,26),(5,626)):
 for _ in range(700):
    e=rng.randint(1,300)
    while (b**e+1)%C:e+=1
    q=(b**e+1)//C
    m=rng.randint(1,6);cs=[];ls=[]
    for i in range(m-1):
        c=rng.randint(-20,20) or 1;l=rng.randint(0,e+10)
        cs.append(C*c);ls.append(l)
    q-=sum(c//C*b**l for c,l in zip(cs,ls));cs.append(C*q);ls.append(0)
    assert sum(c*b**l for c,l in zip(cs,ls))==b**e+1
    assert b**e<=unit_bound(cs,b)
    counts['exact_equation_bound_controls']+=1
    if m<=4 and counts['candidate_controls']<700:
        ans,n=candidates(cs,b,C)
        assert e in ans,(cs,b,C,e,ans)
        assert all(b**x<=unit_bound(cs,b) for x in ans)
        maxstates=max(maxstates,n);maxcand=max(maxcand,len(ans));counts['candidate_controls']+=1
# Independent full forest evaluation vs expansion, arbitrary shapes; also signs
# for selected two-variable coefficients with all other z fixed at >=1.
for _ in range(2000):
    n=rng.randint(2,8);parents=[rng.choice([-1]+list(range(i+1,n))) for i in range(n)]
    coeff=[2**rng.randint(1,5)*5**rng.randint(0,2) for _ in range(n)]
    z=[5**rng.randint(0,4) for _ in range(n)]
    def direct(z):
        vals=[]
        for j in range(n):vals.append(coeff[j]*z[j]*prod(vals[i] for i in range(j) if parents[i]==j)-1)
        return prod(vals[i] for i in range(n) if parents[i]<0)
    poly=expand(parents,coeff);assert eval_poly(poly,z)==direct(z)
    i,j=rng.sample(range(n),2)
    def v(x,y):
        zz=z.copy();zz[i]=x;zz[j]=y;return direct(zz)
    d=v(0,0);B=v(1,0)-d;G=v(0,1)-d;A=v(1,1)-B-G-d
    assert A>0 and B<=0 and G<=0 and (B or G)
    assert v(z[i],z[j])==A*z[i]*z[j]+B*z[i]+G*z[j]+d
    counts['forest_polynomial_controls']+=1
# Actual complete source controls from known balances outside H2.
# (base,C,parents,fixed coefficients,variable exponents,source exponent)
controls=[(5,2,[-1],[4],[0],1),(5,2,[1,2,-1],[16,2,2],[1,0,0],4),
          (2,5,[],[],[],2),(2,5,[1,-1],[1,1],[3,1],6)]
# Binary coefficients may be 1, but variable powers 2^h make actual multipliers >=2.
# Last binary case: 7=2^3-1;13=2*7-1; 5*13=65.
actual=[]
for b,C,par,coef,t,e in controls:
    # expand works for arbitrary positive fixed multipliers, including 1.
    poly=expand(par,coef);cs=[C*c for c,s in poly];z=[b**x for x in t]
    assert C*eval_poly(poly,z)==b**e+1
    assert b**e<=unit_bound(cs,b)
    ans,n=candidates(cs,b,C);assert e in ans
    actual.append(dict(base=b,C=C,e=e,candidates=ans,states=n,terms=len(cs),bound=unit_bound(cs,b)))
print(json.dumps(dict(status='VALUATION_MERGE_CONTROLS_ACCEPTED',counts=dict(counts),max_candidate_states=maxstates,max_candidate_count=maxcand,actual=actual),indent=2,sort_keys=True))
