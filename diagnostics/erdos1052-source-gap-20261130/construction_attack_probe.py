"""Four exact simultaneous-source transformation audits.

Trial division proves every factorization used here. These examples do not
settle the original H2 or provide an infinite family.
"""
from collections import Counter
from functools import lru_cache
from math import prod
from fractions import Fraction
import json


@lru_cache(None)
def factor(n):
    assert n >= 1
    out=[]
    d=2
    while d*d <= n:
        k=0
        while n % d == 0:
            n //= d
            k += 1
        if k:
            out.append((d,k))
        d=3 if d == 2 else d+2
    if n > 1:
        out.append((n,1))
    return tuple(out)


@lru_cache(None)
def expansion(n):
    a=e=0
    visits=Counter()
    for p,k in factor(n):
        if p == 2:
            a += k
        elif p == 5:
            e += k
        else:
            da,de,dv=expansion(p+1)
            assert all(q < p for q,_ in factor(p+1))
            a += k*da
            e += k*de
            visits[p] += k
            visits.update({q:k*t for q,t in dv})
    # Independently check the telescoping expansion product.
    assert n*prod((p+1)**k for p,k in visits.items()) == (
        2**a*5**e*prod(p**k for p,k in visits.items()))
    return a,e,tuple(sorted(visits.items()))


def audit(a,e,m,n):
    assert a >= 1 and e >= 1 and m > 1 and n > 1 and m % 2 == n % 2 == 1
    oldS=(2**a+1)*(5**e+1)
    oa,oe,ov=expansion(oldS)
    assert (oa,oe)==(a+1,e) and all(k==1 for _,k in ov)
    oldP=[p for p,_ in ov]
    assert oldS*prod(p+1 for p in oldP)==2**(a+1)*5**e*prod(oldP)
    U,ru=divmod(2**(a*m)+1,2**a+1)
    V,rv=divmod(5**(e*n)+1,5**e+1)
    assert ru==rv==0
    u,x,uv=expansion(U)
    y,z,vv=expansion(V)
    new=Counter(dict(uv));new.update(dict(vv))
    total=Counter(dict(ov));total.update(new)
    na,ne,nv=expansion((2**(a*m)+1)*(5**(e*n)+1))
    assert dict(nv)==dict(total) and (na,ne)==(oa+u+y,oe+x+z)
    P=sorted(total)
    full_left=(2**(a*m)+1)*(5**(e*n)+1)*prod(p+1 for p in P)
    full_right=2**(a*m+1)*5**(e*n)*prod(P)
    budget_match=(u+y,x+z)==(a*(m-1),e*(n-1))
    collision_free=all(k==1 for k in total.values())
    assert (full_left==full_right)==(budget_match and collision_free)
    return dict(a=a,e=e,m=m,n=n,old_n=str(2**a*5**e*prod(oldP)),
                U=U,V=V,U_factors=factor(U),V_factors=factor(V),
                U_charges=[u,x],V_charges=[y,z],
                actual_incremental_charges=[u+y,x+z],
                required_incremental_charges=[a*(m-1),e*(n-1)],
                overlap_old_new=sorted(set(oldP)&set(new)),
                overlap_U_V=sorted(set(dict(uv))&set(dict(vv))),
                new_repeated_visits={str(p):k for p,k in new.items() if k>1},
                total_repeated_visits={str(p):k for p,k in total.items() if k>1},
                budgets_match=budget_match,collision_free=collision_free,
                exact_balance=full_left==full_right,
                unitary_abundancy=str(2*Fraction(full_left,full_right)))


if __name__=='__main__':
    cases=[(2,1,3,3),(2,1,3,7),(6,1,3,3),(18,4,3,3)]
    print(json.dumps(dict(arithmetic='exact trial division and integer products',
                         scope='four transformation audits, not a finiteness theorem',
                         cases=[audit(*c) for c in cases]),indent=2))
