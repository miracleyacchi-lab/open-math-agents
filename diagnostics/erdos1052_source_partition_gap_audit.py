#!/usr/bin/env python3
"""Exact audit of source-partition bounds for Erdos 1052.

This audits arithmetic certificates used in a mathematical research note.
It is not a Lean proof and does not prove a uniform upper bound on a.
Only the Python standard library is used. All acceptance decisions use
integers or fractions; no floating-point primality, logs, or comparisons.

Assumed full balance:
 (2**a+1)*(5**e+1)*prod(p+1) == 2**(a+1)*5**e*prod(p).
P contains distinct odd primes other than 5. The full balance implies
squarefree, collision-free successor forests. S5 is the full descendant
closure of ALL ordinary prime factors of 5**e+1. Put
 m=sum(v2(p+1),p in S5), k=e-sum(v5(p+1),p in S5).
Then 2**m < 5**k < 2**(m+1). In particular m=floor(k*log_2(5)).

The elementary branch minima audited here apply to e>4 and 8 not dividing e:
 e odd: k>=7; e=2 mod4: k>=5; e=4 mod8: k>=6.
They do not require the other finite H2 exponent exclusions.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
import json


def valuation(n, p):
    assert n > 0 and p > 1
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def prime(n):
    if n < 2:
        return False
    return all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    """Complete trial division, used only on small exact controls."""
    ans = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans


def ordinary_factors(n):
    return {p: v for p, v in factor(n).items() if p not in (2, 5)}


def abundance(S):
    return prod((F(p + 1, p) for p in S), start=F(1))


def successor_closure(source):
    roots = ordinary_factors(source)
    assert all(v == 1 for v in roots.values())
    seen = set()
    todo = list(roots)
    while todo:
        p = todo.pop()
        assert p not in seen, 'ordinary-prime collision'
        seen.add(p)
        children = ordinary_factors(p + 1)
        assert all(v == 1 for v in children.values()), 'ordinary-prime square'
        assert all(q < p for q in children)
        todo.extend(children)
    return seen


def m_from_k(k):
    """An integer implementation of floor(k*log_2(5))."""
    assert k >= 1
    return (5**k).bit_length() - 1


def audit_known_solutions():
    examples = [
        (2, 1, {3}, 60),
        (6, 1, {3, 7, 13}, 87360),
        (18, 4, {3, 7, 11, 13, 19, 37, 79, 109, 157, 313},
         146361946186458562560000),
    ]
    rows = []
    for a, e, P, n in examples:
        assert all(prime(p) and p not in (2, 5) for p in P)
        assert 2**a * 5**e * prod(P) == n
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
        S2, S5 = successor_closure(2**a+1), successor_closure(5**e+1)
        assert not S2 & S5 and S2 | S5 == P
        tau = valuation(2**a+1, 5)
        U2, U5 = [sum(valuation(p+1, 2) for p in S) for S in (S2, S5)]
        V2, V5 = [sum(valuation(p+1, 5) for p in S) for S in (S2, S5)]
        k = e - V5
        assert U2+U5 == a and tau+V2+V5 == e
        assert k == tau+V2 and U5 == m_from_k(k)
        assert 2**U5 < 5**k < 2**(U5+1)
        assert abundance(S5) == F(2**(U5+1)*5**V5, 5**e+1)
        assert abundance(S2) == F(5**k, 2**U5) / (1+F(1, 2**a))
        rows.append(dict(a=a, e=e, S2=sorted(S2), S5=sorted(S5),
                         U5=U5, V5=V5, k=k))
    return rows


def exact_weighted_max_good_primes(budget=5):
    """Certificate for ALL primes p=1 mod3 with sum v2(p+1)<=5.

    For each possible weight u, list enough smallest primes of that weight
    to cover at most floor(5/u) choices. Larger primes cannot improve any
    choice of the class count. This reduces the infinite optimization to
    a complete finite list of count vectors.
    """
    assert budget == 5
    classes = {}
    for u in range(1, budget+1):
        need = budget//u
        candidates = [p for p in range(2, 98)
                      if prime(p) and p % 3 == 1 and valuation(p+1, 2) == u]
        assert len(candidates) >= need
        classes[u] = candidates[:need]
    assert classes == {1:[13,37,61,73,97], 2:[19,43], 3:[7], 4:[79], 5:[31]}
    best, best_set = F(1), ()
    for counts in product(*(range(len(classes[u])+1) for u in classes)):
        if sum(u*c for u,c in zip(classes, counts)) > budget:
            continue
        S = tuple(p for u,c in zip(classes, counts) for p in classes[u][:c])
        value = abundance(S)
        if value > best:
            best, best_set = value, S
    assert best == F(608,481) and set(best_set) == {7,13,37}
    return {'maximum':str(best), 'attainers':sorted(best_set), 'classes':classes}


def audit_branch_minima():
    core_odd, core_2, core_4 = F(4,3), F(16,13), F(320,313)
    C = {k:F(2**(m_from_k(k)+1),5**k) for k in range(1,8)}
    assert [m_from_k(k) for k in range(1,8)] == [2,4,6,9,11,13,16]
    # Equal budgets at k=1,2,3, respectively, allow only the e=1,2,4 core.
    assert C[2] < core_odd and C[3] < core_odd
    assert C[3] < core_2
    assert C[5] < core_odd and C[6] < core_odd
    # Odd e, k=4: all S5 primes other than3 are 1 mod3.
    assert C[4]/core_odd == F(768,625)
    assert F(20,19) < F(38,37)**2
    # If7 absent,13 absent. Per unit of U, each other factor <=38/37.
    assert F(38,37)**7 < F(768,625)/(1+F(1,5**3))
    # Therefore7 is present. Removing{3,7} leaves U=4.
    assert C[4]/(F(4,3)*F(8,7)) == F(672,625)
    assert F(14,13) > F(672,625)  # excludes13
    assert F(40,37) > F(672,625)  # excludes37 and its required child19
    small = [p for p in range(7,139) if prime(p) and p % 3 == 1]
    assert small == [7,13,19,31,37,43,61,67,73,79,97,103,109,127]
    assert valuation(31+1,2) == 5
    assert ordinary_factors(43+1) == {11:1} and 11 % 3 == 2
    assert ordinary_factors(61+1) == {31:1}
    assert ordinary_factors(67+1) == {17:1} and 17 % 3 == 2
    assert ordinary_factors(73+1) == {37:1}
    target_min = F(672,625)/(1+F(1,5**5))
    # If19 absent every residual prime>=79, with at most4 primes.
    assert F(80,79)**4 < target_min
    # If19 present its U=2 leaves at most2 other primes, all>=139.
    assert valuation(19+1,2) == 2
    assert valuation(79+1,2) == 4
    assert ordinary_factors(97+1) == {7:2}  # a forbidden ordinary square
    assert valuation(103+1,2) == 3
    assert ordinary_factors(109+1) == {11:1}
    assert valuation(127+1,2) == 7
    assert F(20,19)*F(140,139)**2 < target_min
    # Even e=2mod4, k=4: remove{13,7}; U=5, no3, all remaining primes>=19.
    assert C[4]/core_2 == F(832,625) < F(4,3)
    assert F(20,19)**5 < F(13,10) < F(416,315)
    assert F(416,315) == F(832,625)/(1+F(1,5**3))
    # Even e=4mod8,k=4: remove{313,157,79}; U=3.
    assert C[4]/core_4 == F(5008,3125)
    assert F(56,39) < F(3,2)  # with3: at most one u=1 prime, p>=13
    assert F(8,7)**3 < F(3,2)  # without3: at most3 primes, p>=7
    assert F(3,2) < F(2504,1625) == F(5008,3125)/(1+F(1,5**2))
    # Even e=4mod8,k=5: residual U=5, target<4/3 => no3 => allp=1mod3.
    assert C[5]/core_4 == F(20032,15625) < F(4,3)
    max_certificate = exact_weighted_max_good_primes()
    assert F(608,481) < F(20032,15625)/(1+F(1,5**4))
    return {'e_odd':7, 'e_mod4_eq2':5, 'e_mod8_eq4':6,
            'weighted_max_certificate':max_certificate}


def ceil_fraction(x):
    return -((-x.numerator)//x.denominator)


def log_series_bounds(z, terms=96):
    """Bounds log((1+z)/(1-z)); exact series and geometric tail."""
    assert 0 <= z < 1
    lower = 2*sum((z**(2*r+1)/(2*r+1) for r in range(terms)), F())
    error = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower, lower+error


def log5_integer_bounds(n, terms=96):
    assert n >= 1
    if n == 1:
        return F(), F()
    j = n.bit_length()-1
    l2,u2 = log_series_bounds(F(1,3), terms)
    ratio = F(n,2**j)
    lr,ur = log_series_bounds((ratio-1)/(ratio+1), terms)
    l54,u54 = log_series_bounds(F(1,9), terms)
    l5,u5 = 2*l2+l54, 2*u2+u54
    return (j*l2+lr)/u5, (j*u2+ur)/l5


def certified_floor_log5_pow2_root(t, root):
    """Certify floor(log_5(2**t * root)) without constructing 2**t."""
    l2,u2 = log5_integer_bounds(2)
    lr,ur = log5_integer_bounds(root)
    lo,hi = (t*l2+lr).__floor__(), (t*u2+ur).__floor__()
    assert lo == hi, 'increase the rational log-series precision'
    return lo


def floor_log5_fraction(x):
    assert x >= 1
    lo,hi = 0,x.numerator.bit_length()
    while lo+1 < hi:
        mid = (lo+hi)//2
        if 5**mid*x.denominator <= x.numerator:
            lo = mid
        else:
            hi = mid
    assert 5**lo*x.denominator <= x.numerator < 5**(lo+1)*x.denominator
    return lo


def gap_bound(k, core_u=0, core_v=0, core_root=1, exact=True):
    m = m_from_k(k)
    H, K = m-core_u, k+core_v
    C = F(2**(H+1)*core_root, 5**K)
    assert H >= 0 and 1 < C < 2 and core_root % 5 != 0
    A = 1
    for j in range(1,H+1):
        A = 1+j*A
    E_coarse = K*(A-1)+certified_floor_log5_pow2_root(H+2*A-1,core_root)
    ans = dict(k=k, m=m, residual_U=H, K=K, target=str(C), A_H=A, gap_numerator=1,
               E_coarse=E_coarse)
    if exact:
        eta = C-1
        for j in range(1,H+1):
            M = ceil_fraction(2*C/eta)
            # Conservative variant requested in review: numerator one.
            # The stronger 2**j variant remains valid with the original
            # smaller-set induction, but is not used for these bounds.
            eta = min(eta/2, F(1, 5**K*M**j))
        # (1+5**(-e))*F(S)=C and gap>=eta imply 5**e+1<=C/eta.
        E_exact = floor_log5_fraction(C/eta-1)
        assert E_exact <= E_coarse
        ans.update(E_exact=E_exact, eta_denominator_bits=eta.denominator.bit_length())
    return ans


def audit_gap_bounds():
    rows = [gap_bound(5,4,0,13), gap_bound(6,6,1,313),
            gap_bound(7,2,0,3,exact=False)]
    assert rows[0]['E_exact'] == 58317 and rows[0]['E_coarse'] == 80299
    assert rows[1]['E_exact'] == 78246 and rows[1]['E_coarse'] == 107699
    assert rows[2]['E_coarse'] == 1862945450288
    # Check the compact D recurrence in small exactly constructed cases.
    for K in (1,4,7):
        D, A = 5**K,1
        for j in range(1,6):
            D = 5**K*4**j*D**j
            A = 1+j*A
            assert 4*D == (4*5**K)**A
    # Independent integer controls of the rational logarithm certificates.
    for t,root in [(19,313),(331,13),(13707,3)]:
        cert = certified_floor_log5_pow2_root(t,root)
        assert 5**cert <= 2**t*root < 5**(cert+1)
    return rows


def main():
    controls = audit_known_solutions()
    print(json.dumps({'known_solution_controls':controls}, indent=2))
    print('SOURCE_PARTITION_IDENTITIES_ACCEPTED')
    minima = audit_branch_minima()
    print(json.dumps({'branch_minima':minima}, indent=2))
    print('SOURCE_CROSS_BUDGET_LOWER_BOUNDS_ACCEPTED')
    bounds = audit_gap_bounds()
    print(json.dumps({'source_gap_bounds':bounds}, indent=2))
    print('SOURCE_GAP_BOUNDS_EXACT_ACCEPTED')
    print('RESEARCH_NUMERICAL_AUDIT_COMPLETED_NOT_A_LEAN_PROOF')


if __name__ == '__main__':
    main()
