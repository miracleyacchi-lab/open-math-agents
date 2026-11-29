#!/usr/bin/env python3
"""Exact exponent-only sieve for the assigned Erdos1052 H2.

Construct an unbounded family of (e,a) pairs satisfying every DISPLAYED
H2 arithmetic congruence and every already-verified small-seed
odd-multiple exclusion. This does NOT construct unitary-perfect numbers;
the global unitary-divisor balance is deliberately NOT assumed.

Family: e=67, a=2*p for every prime p>59.
Existence of arbitrarily large p is Euclid's theorem.
"""
from math import isqrt

E_FORBIDDEN_D = (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
A_FORBIDDEN_R = (2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,
                 19,21,22,23,25,26,27,28,29,30,31,32)
E_FORBIDDEN_L = (11497,18013,11071)
E_NEW_ODD_SEEDS = (11,43,61,97,107,127)
A_DIRECT_ODD_SEEDS = (10,14,26,34,46,86)
A_SUCCESSOR_ODD_SEEDS = (18,38,42,62,86,102,118)

def is_prime(n: int) -> bool:
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def forbidden_odd_multiple(x: int, d: int) -> bool:
    return x%d==0 and (x//d)%2==1

def exact_H2_arithmetic_conditions(e: int, a: int) -> bool:
    return (
      e>=41
      and (e%2==0 or e%6==1)
      and all(e%(2*d)!=d for d in E_FORBIDDEN_D)
      and a%6 not in (3,5)
      and a%10 != 5
      and a%14 != 7
      and all(a%(2**(r+1))!=2**r for r in A_FORBIDDEN_R)
      and e%8 != 0
      and all(e%l!=0 for l in E_FORBIDDEN_L)
    )

def all_known_extra_odd_seed_filters(e: int,a: int) -> bool:
    if e%2==0:
        return True  # These finite supplementary filters assume e odd.
    return (a%4==2
        and all(e%d for d in E_NEW_ODD_SEEDS)
        and all(not forbidden_odd_multiple(a,d)
                for d in A_DIRECT_ODD_SEEDS+A_SUCCESSOR_ODD_SEEDS))

if __name__=="__main__":
    e=67
    assert exact_H2_arithmetic_conditions(e,122)
    count=0
    for p in range(61,1000):
        if not is_prime(p):continue
        a=2*p
        assert exact_H2_arithmetic_conditions(e,a),(e,a)
        assert all_known_extra_odd_seed_filters(e,a),(e,a)
        count+=1
        if count<=8:
            print("EXPONENT_FILTER_SURVIVOR",{"e":e,"a":a,"prime_p":p})
    assert count>100
    print("H2_EXPONENT_SIEVE_UNBOUNDED_SYMBOLIC_FAMILY e=67, a=2*p, all primes p>59")
    print("IMPORTANT: not a unitary-perfect number construction")
