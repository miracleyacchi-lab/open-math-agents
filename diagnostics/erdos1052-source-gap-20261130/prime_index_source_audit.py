"""Exact certificate for the prime-index source obstruction at r=67.

No probable-prime routine is used. Small factors are proved prime by trial
division; the large cyclotomic value is proved prime by a full Lucas certificate.
This is an audit and an exponent exclusion, not a proof of the original H2.
"""
from math import gcd, prod, isqrt
import json


def trial_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d != 0 for d in range(3, isqrt(n)+1, 2))


def main():
    r=67
    N=11293772630057337854244300009061892827351888021
    assert N==(5**r+1)//6 and 6*N==5**r+1
    factors={2:2,3:1,5:1,7:1,23:1,31:1,67:1,199:1,
             5281:1,12207031:1,595123:1,190771747:1,386478495679:1}
    assert prod(p**k for p,k in factors.items())==N-1
    assert all(trial_prime(p) for p in factors)
    base=2
    assert pow(base,N-1,N)==1
    residues={p:pow(base,(N-1)//p,N) for p in factors}
    assert all(gcd(t-1,N)==1 for t in residues.values())
    # Lucas criterion: every prime divisor l of N has N-1 dividing
    # ord_l(base), hence l >= N. Consequently N itself is prime.
    core={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}
    locked={7:13,13:103,19:37,31:61,37:73,79:157,157:313,199:397}
    assert all((pow(5,r,p)+1)%p!=0 for p in core-{3})
    assert all((N+1)%p!=0 for p in locked)
    assert (N+1)%7717==0 and trial_prime(7717)
    assert 7717+1==2*17*227 and trial_prime(17) and trial_prime(227)
    assert 17+1==2*3**2
    assert pow(5,r,N)==N-1
    # Since r is prime and 5 != -1 mod N, this certifies order exactly 2r.
    assert trial_prime(r) and 5%N!=N-1
    assert N%(6*r)==1
    dlist=[5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38]
    llist=[11497,18013,11071]
    assert r>=41 and r%6==1 and r%8!=0
    assert all(r%(2*d)!=d for d in dlist)
    assert all(r%l!=0 for l in llist)
    result={
        'r':r, 'cyclotomic_value':str(N),
        'definition':'Phi_(2r)(5)=(5^r+1)/6 for odd prime r',
        'prime_certificate':{
            'criterion':'full Lucas primality criterion',
            'base':base,
            'factorization_of_N_minus_1':{str(p):k for p,k in sorted(factors.items())},
            'factor_primality':'exhaustive trial division',
            'base_pow_N_minus_1_mod_N':pow(base,N-1,N),
            'proper_exponent_residues':{str(p):str(t) for p,t in sorted(residues.items())},
            'all_required_gcds_are_1':True},
        'order_of_5_mod_N':2*r,
        'N_mod_6r':N%(6*r),
        'other_core_source_roots':[],
        'direct_locked_child_hits_from_N':[],
        'deep_collision':{'chain':[str(N),7717,17,3],
                          'N_plus_1_div_7717':str((N+1)//7717),
                          '7717_plus_1':{'2':1,'17':1,'227':1},
                          '17_plus_1':{'2':1,'3':2}},
        'all_original_e_side_filters_pass':True,
        'is_actual_solution':False,
        'conclusion':'Every odd e divisible by67 is excluded by the exact closure collision.'}
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
