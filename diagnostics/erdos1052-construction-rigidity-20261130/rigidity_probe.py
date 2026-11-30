#!/usr/bin/env python3
"""Exact small-range regression for the source reconstruction criterion.

Trial division only; no probable-prime test or approximate arithmetic.
The finite run is a regression, not a boundedness/nonboundedness proof.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import prod
import argparse
import json


@lru_cache(None)
def factor(n):
    if n < 1:
        raise ValueError('factorization requires a positive integer')
    result = []
    d = 2
    while d*d <= n:
        power = 0
        while n % d == 0:
            n //= d
            power += 1
        if power:
            result.append((d,power))
        d = 3 if d == 2 else d+2
    if n > 1:
        result.append((n,1))
    return tuple(result)


@lru_cache(None)
def expansion(n):
    """Return (two charge, five charge, tuple of ordinary visit counts)."""
    two = five = 0
    visits = Counter()
    for p,k in factor(n):
        if p == 2:
            two += k
        elif p == 5:
            five += k
        else:
            assert all(q < p for q,_ in factor(p+1))
            a,e,descendants = expansion(p+1)
            two += k*a
            five += k*e
            visits[p] += k
            visits.update({q:k*m for q,m in descendants})
    return two,five,tuple(sorted(visits.items()))


def inspect(a,e):
    b2,b5,bv = expansion(2**a+1)
    f2,f5,fv = expansion(5**e+1)
    counts = Counter(dict(bv)); counts.update(dict(fv))
    support = sorted(counts)
    collision_free = all(m==1 for m in counts.values())
    budgets = b2+f2 == a+1 and b5+f5 == e
    E_left = (2**a+1)*(5**e+1)*prod(p+1 for p in support)
    E_right = 2**(a+1)*5**e*prod(support)
    assert (E_left == E_right) == (collision_free and budgets)
    # The expansion identity is verified independently as integer products.
    assert (2**a+1)*(5**e+1)*prod((p+1)**m for p,m in counts.items()) == (
        2**(b2+f2)*5**(b5+f5)*prod(p**m for p,m in counts.items()))
    candidate_n = 2**a*5**e*prod(support)
    abundance = Fraction(E_left,candidate_n)
    defect = prod((Fraction(p,p+1)**(m-1) for p,m in counts.items()),start=Fraction(1))
    relaxed = Fraction(2**(b2+f2)*5**(b5+f5),2**a*5**e)
    assert abundance == relaxed*defect
    if budgets:
        assert abundance == 2*defect
    return {
        'a':a,'e':e,'two_budget':b2+f2,'five_budget':b5+f5,
        'collision_free':collision_free,'budgets_match':budgets,
        'support':support,'repeated_visits':{str(p):m for p,m in counts.items() if m>1},
        'exact_balance':E_left == E_right,
        'unitary_abundancy':str(abundance),'multiplicity_defect':str(defect),
        'n':str(2**a*5**e*prod(support)) if E_left == E_right else None,
    }


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-a',type=int,default=24)
    ap.add_argument('--max-e',type=int,default=12)
    args=ap.parse_args()
    checked=0; valid=[]; budget_collisions=[]; collision_free_failures=[]
    for a in range(1,args.max_a+1):
        for e in range(1,args.max_e+1):
            record=inspect(a,e); checked += 1
            if record['exact_balance']: valid.append(record)
            elif record['budgets_match']: budget_collisions.append(record)
            elif record['collision_free'] and len(collision_free_failures)<3:
                collision_free_failures.append(record)
    print(json.dumps({
        'checked_pairs':checked,'range':{'max_a':args.max_a,'max_e':args.max_e},
        'arithmetic':'Exact integer trial division and exact products',
        'scope':'Finite regression only; no claim about exponents outside the range',
        'valid_balances':valid,'budget_match_with_collisions':budget_collisions,
        'collision_free_but_unbalanced_examples':collision_free_failures,
    },indent=2))


if __name__=='__main__': main()
