"""Exact, standard-library verification of three source-abundance certificates.

The embedded data contains prime proofs and divisibility paths. No factorization,
probable-prime testing, floating-point thresholds, or network calls are used.
Run: python3 erdos1052_source_abundance_certificates.py
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

DATA = {'cases': [{'d': 44,
            'paths': [[9080418348371887359375390001, 4540209174185943679687695001, 31199796233, 3],
                      [9080418348371887359375390001, 4540209174185943679687695001, 7],
                      [9080418348371887359375390001,
                       4540209174185943679687695001,
                       31199796233,
                       7853,
                       11],
                      [9080418348371887359375390001,
                       4540209174185943679687695001,
                       31199796233,
                       7853,
                       17],
                      [9080418348371887359375390001,
                       4540209174185943679687695001,
                       170398682912111,
                       10836269,
                       19],
                      [9080418348371887359375390001, 4540209174185943679687695001, 61, 31],
                      [9080418348371887359375390001,
                       4540209174185943679687695001,
                       170398682912111,
                       3947,
                       47],
                      [9080418348371887359375390001,
                       4540209174185943679687695001,
                       170398682912111,
                       10836269,
                       6337,
                       3169,
                       317,
                       53],
                      [9080418348371887359375390001, 4540209174185943679687695001, 61]],
            'subset': [3, 7, 11, 17, 19, 31, 47, 53, 61]},
           {'d': 46,
            'paths': [[5465713352000770660547109750601, 2732856676000385330273554875301, 3581, 3],
                      [13, 7],
                      [13],
                      [5465713352000770660547109750601,
                       2732856676000385330273554875301,
                       1417201861611889,
                       35839087,
                       60539,
                       1009,
                       101,
                       17],
                      [5465713352000770660547109750601,
                       2732856676000385330273554875301,
                       1417201861611889,
                       35839087,
                       37,
                       19],
                      [5465713352000770660547109750601,
                       2732856676000385330273554875301,
                       20711305403,
                       575314039,
                       1609,
                       23],
                      [5465713352000770660547109750601,
                       2732856676000385330273554875301,
                       1417201861611889,
                       35839087,
                       37],
                      [5465713352000770660547109750601,
                       2732856676000385330273554875301,
                       1417201861611889,
                       1061,
                       59],
                      [5465713352000770660547109750601,
                       2732856676000385330273554875301,
                       20711305403,
                       575314039,
                       1277,
                       71]],
            'subset': [3, 7, 13, 17, 19, 23, 37, 59, 71]},
           {'d': 58,
            'paths': [[1334402673828313149547634216455312875601, 163, 41, 3],
                      [13, 7],
                      [1334402673828313149547634216455312875601,
                       4093259735669672237876178578083781827,
                       11329,
                       11],
                      [13],
                      [1334402673828313149547634216455312875601,
                       4093259735669672237876178578083781827,
                       1153,
                       577,
                       17],
                      [1334402673828313149547634216455312875601,
                       4093259735669672237876178578083781827,
                       7873,
                       31],
                      [1334402673828313149547634216455312875601, 163, 41]],
            'subset': [3, 7, 11, 13, 17, 31, 41]}],
 'primality_certificates': {'1009': {'trial_division': True},
                            '101': {'trial_division': True},
                            '1030330938209': {'factors': {'11': 1, '13': 1, '2': 5, '225159733': 1},
                                              'witness': 3},
                            '104791019': {'factors': {'2': 1, '52395509': 1}, 'witness': 2},
                            '1061': {'trial_division': True},
                            '107': {'trial_division': True},
                            '10836269': {'factors': {'2': 2, '467': 1, '5801': 1}, 'witness': 2},
                            '11': {'trial_division': True},
                            '113': {'trial_division': True},
                            '11329': {'trial_division': True},
                            '1153': {'trial_division': True},
                            '1187': {'trial_division': True},
                            '1190807': {'factors': {'19': 1, '2': 1, '31337': 1}, 'witness': 5},
                            '12207031': {'factors': {'11': 1, '2': 1, '3': 1, '5': 1, '521': 1, '71': 1},
                                         'witness': 6},
                            '1277': {'trial_division': True},
                            '12848347': {'factors': {'107': 1, '2': 1, '3': 2, '7': 1, '953': 1},
                                         'witness': 3},
                            '13': {'trial_division': True},
                            '130091553045323': {'factors': {'104791019': 1,
                                                            '11': 1,
                                                            '2': 1,
                                                            '73': 1,
                                                            '773': 1},
                                                'witness': 2},
                            '1334402673828313149547634216455312875601': {'factors': {'19531': 1,
                                                                                     '2': 4,
                                                                                     '234750601': 1,
                                                                                     '29': 1,
                                                                                     '3': 1,
                                                                                     '313': 1,
                                                                                     '449': 1,
                                                                                     '5': 2,
                                                                                     '59509429687890001': 1},
                                                                         'witness': 17},
                            '1417201861611889': {'factors': {'11': 1, '2': 4, '3': 2, '894698144957': 1},
                                                 'witness': 7},
                            '1609': {'trial_division': True},
                            '1621': {'trial_division': True},
                            '163': {'trial_division': True},
                            '17': {'trial_division': True},
                            '170398682912111': {'factors': {'176053': 1,
                                                            '2': 1,
                                                            '30427': 1,
                                                            '3181': 1,
                                                            '5': 1},
                                                'witness': 11},
                            '176053': {'trial_division': True},
                            '181': {'trial_division': True},
                            '185947': {'trial_division': True},
                            '19': {'trial_division': True},
                            '19531': {'trial_division': True},
                            '20711305403': {'factors': {'1187': 1, '2': 1, '8724223': 1}, 'witness': 2},
                            '217445424629': {'factors': {'12848347': 1, '2': 2, '4231': 1},
                                             'witness': 2},
                            '225159733': {'factors': {'113': 1, '2': 2, '3': 2, '7': 1, '7907': 1},
                                          'witness': 2},
                            '23': {'trial_division': True},
                            '234750601': {'factors': {'2': 3, '3': 2, '31': 1, '5': 2, '601': 1, '7': 1},
                                          'witness': 13},
                            '241': {'trial_division': True},
                            '2458607': {'factors': {'2': 1, '29983': 1, '41': 1}, 'witness': 5},
                            '2732856676000385330273554875301': {'factors': {'1030330938209': 1,
                                                                            '12207031': 1,
                                                                            '2': 2,
                                                                            '23': 1,
                                                                            '3': 1,
                                                                            '5': 2,
                                                                            '5281': 1,
                                                                            '67': 1,
                                                                            '89': 1},
                                                                'witness': 2},
                            '29': {'trial_division': True},
                            '2909': {'trial_division': True},
                            '29983': {'trial_division': True},
                            '3': {'trial_division': True},
                            '30427': {'trial_division': True},
                            '31': {'trial_division': True},
                            '31199796233': {'factors': {'11': 1, '2': 3, '37': 1, '9582247': 1},
                                            'witness': 3},
                            '313': {'trial_division': True},
                            '31337': {'trial_division': True},
                            '3169': {'trial_division': True},
                            '317': {'trial_division': True},
                            '3181': {'trial_division': True},
                            '3581': {'trial_division': True},
                            '35839087': {'factors': {'181': 1, '2': 1, '3': 1, '541': 1, '61': 1},
                                         'witness': 5},
                            '36263': {'trial_division': True},
                            '3643': {'trial_division': True},
                            '37': {'trial_division': True},
                            '390001': {'trial_division': True},
                            '3947': {'trial_division': True},
                            '39792659': {'factors': {'107': 1, '185947': 1, '2': 1}, 'witness': 2},
                            '4093259735669672237876178578083781827': {'factors': {'130091553045323': 1,
                                                                                  '2': 1,
                                                                                  '217445424629': 1,
                                                                                  '3': 1,
                                                                                  '36263': 1,
                                                                                  '665051': 1},
                                                                      'witness': 2},
                            '41': {'trial_division': True},
                            '4231': {'trial_division': True},
                            '449': {'trial_division': True},
                            '4540209174185943679687695001': {'factors': {'11': 1,
                                                                         '13': 1,
                                                                         '2': 3,
                                                                         '241': 1,
                                                                         '3': 1,
                                                                         '41': 1,
                                                                         '5': 4,
                                                                         '521': 1,
                                                                         '632133361': 1,
                                                                         '71': 1,
                                                                         '9161': 1},
                                                             'witness': 35},
                            '467': {'trial_division': True},
                            '47': {'trial_division': True},
                            '5': {'trial_division': True},
                            '521': {'trial_division': True},
                            '52395509': {'factors': {'11': 1, '1190807': 1, '2': 2}, 'witness': 2},
                            '5281': {'trial_division': True},
                            '53': {'trial_division': True},
                            '541': {'trial_division': True},
                            '5465713352000770660547109750601': {'factors': {'1030330938209': 1,
                                                                            '12207031': 1,
                                                                            '2': 3,
                                                                            '23': 1,
                                                                            '3': 1,
                                                                            '5': 2,
                                                                            '5281': 1,
                                                                            '67': 1,
                                                                            '89': 1},
                                                                'witness': 11},
                            '575314039': {'factors': {'13': 1, '2': 1, '2458607': 1, '3': 2},
                                          'witness': 11},
                            '577': {'trial_division': True},
                            '5801': {'trial_division': True},
                            '59': {'trial_division': True},
                            '59509429687890001': {'factors': {'13': 1,
                                                              '2': 4,
                                                              '3': 2,
                                                              '31': 1,
                                                              '390001': 1,
                                                              '5': 4,
                                                              '601': 1,
                                                              '7': 1},
                                                  'witness': 22},
                            '601': {'trial_division': True},
                            '60539': {'trial_division': True},
                            '61': {'trial_division': True},
                            '632133361': {'factors': {'2': 4, '241': 1, '3': 2, '3643': 1, '5': 1},
                                          'witness': 13},
                            '6337': {'trial_division': True},
                            '665051': {'trial_division': True},
                            '67': {'trial_division': True},
                            '7': {'trial_division': True},
                            '71': {'trial_division': True},
                            '73': {'trial_division': True},
                            '773': {'trial_division': True},
                            '7853': {'trial_division': True},
                            '7873': {'trial_division': True},
                            '7907': {'trial_division': True},
                            '8724223': {'factors': {'13': 1, '1621': 1, '2': 1, '23': 1, '3': 2},
                                        'witness': 3},
                            '89': {'trial_division': True},
                            '894698144957': {'factors': {'11': 1,
                                                         '2': 2,
                                                         '39792659': 1,
                                                         '7': 1,
                                                         '73': 1},
                                             'witness': 3},
                            '9080418348371887359375390001': {'factors': {'11': 1,
                                                                         '13': 1,
                                                                         '2': 4,
                                                                         '241': 1,
                                                                         '3': 1,
                                                                         '41': 1,
                                                                         '5': 4,
                                                                         '521': 1,
                                                                         '632133361': 1,
                                                                         '71': 1,
                                                                         '9161': 1},
                                                             'witness': 23},
                            '9161': {'trial_division': True},
                            '953': {'trial_division': True},
                            '9582247': {'factors': {'2': 1, '2909': 1, '3': 3, '61': 1}, 'witness': 3}}}
CERT={int(p):record for p,record in DATA['primality_certificates'].items()}

@lru_cache(None)
def is_certified_prime(p):
    if p==2:return True
    if p<2 or p%2==0:return False
    record=CERT[p]
    if record.get('trial_division'):
        assert p<1_000_000
        return all(p%d for d in range(3,isqrt(p)+1,2))
    fs={int(q):int(k) for q,k in record['factors'].items()}
    assert all(k>0 for k in fs.values())
    assert prod(q**k for q,k in fs.items())==p-1
    assert all(is_certified_prime(q) for q in fs)
    a=record['witness']
    assert pow(a,p-1,p)==1
    assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fs)
    return True

def exact_prime_factors(n):
    """Trial division, used only for small known-positive controls."""
    out={};d=2
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out

def check_known(a,e,expected_P):
    supply={};pending=[]
    for name,n in [('2-source',2**a+1),('5-source',5**e+1)]:
        for p,k in exact_prime_factors(n).items():
            if p in(2,5):continue
            assert k==1 and p not in supply
            supply[p]=name;pending.append(p)
    done=set()
    while pending:
        q=pending.pop()
        if q in done:continue
        done.add(q)
        for p,k in exact_prime_factors(q+1).items():
            if p in(2,5):continue
            assert k==1 and p not in supply
            supply[p]=q;pending.append(p)
    assert done==set(expected_P)
    left=(2**a+1)*(5**e+1)*prod(p+1 for p in done)
    right=2**(a+1)*5**e*prod(done)
    assert left==right
    return 2**a*5**e*prod(done)

def main():
    for case in DATA['cases']:
        d=case['d'];subset=case['subset']
        assert d > 0
        assert len(subset) == len(set(subset)), 'The abundance bound requires distinct primes.'
        assert sorted(path[-1] for path in case['paths'])==subset
        for path in case['paths']:
            assert all(p not in(2,5) and is_certified_prime(p) for p in path)
            root=path[0]
            assert pow(5,d,root)==root-1
            assert all((p+1)%q==0 for p,q in zip(path,path[1:]))
        f=prod(Fraction(p+1,p) for p in subset)
        assert f>2
        print(f'd={d}: all e=d*odd are excluded; forced subset={subset}; F={f}>2')
    assert check_known(2,1,[3])==60
    assert check_known(6,1,[3,7,13])==87360
    assert check_known(18,4,[3,7,11,13,19,37,79,109,157,313])==146361946186458562560000
    print('SOURCE_ABUNDANCE_AND_KNOWN_SOLUTION_CERTIFICATES_ACCEPTED')

if __name__=='__main__':main()
