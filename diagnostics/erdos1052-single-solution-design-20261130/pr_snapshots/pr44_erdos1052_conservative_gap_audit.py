#!/usr/bin/env python3
"""Exact conservative rational-product-gap audit for Erdos 1052.

This file implements the requested numerator-1 recurrence:
 eta_j = min(eta_(j-1)/2, 1/(5**K * M_j**j)),
 M_j = ceil(2*C/eta_(j-1)).

The stronger numerator-2**j recurrence in PR #43 was already valid:
sets of size < j use the preceding inductive bound, while sets of size
j have the required 2**j divisibility. Equivalently use the actual size
h and (2/M_j)**h >= (2/M_j)**j. We retain this observation as a separate
arithmetic control rather than falsely retracting the stronger theorem.

This is a standard-library arithmetic audit, not a Lean proof or a
proof of the original uniform upper bound on a.
"""
from fractions import Fraction as F
from math import prod
import json


def ceil_fraction(x):
    return -((-x.numerator)//x.denominator)


def m_from_k(k):
    assert k >= 1
    return (5**k).bit_length()-1


def log_series_bounds(z, terms=96):
    """Bounds log((1+z)/(1-z)) with an exact geometric tail."""
    assert 0 <= z < 1 and terms >= 1
    lower = 2*sum((z**(2*r+1)/(2*r+1) for r in range(terms)), F())
    tail = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower, lower+tail


def log5_integer_bounds(n, terms=96):
    assert n >= 1
    if n == 1:
        return F(), F()
    j = n.bit_length()-1
    l2,u2 = log_series_bounds(F(1,3), terms)
    ratio = F(n, 2**j)
    lr,ur = log_series_bounds((ratio-1)/(ratio+1), terms)
    l54,u54 = log_series_bounds(F(1,9), terms)
    l5,u5 = 2*l2+l54, 2*u2+u54
    return (j*l2+lr)/u5, (j*u2+ur)/l5


def certified_floor_log5_pow2_root(t, root):
    """Certify floor(log_5(2**t * root)) without constructing 2**t."""
    assert t >= 0 and root >= 1
    l2,u2 = log5_integer_bounds(2)
    lr,ur = log5_integer_bounds(root)
    lo = (t*l2+lr).__floor__()
    hi = (t*u2+ur).__floor__()
    assert lo == hi, 'rational logarithm interval needs more terms'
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


def recurrence(C, K, H, numerator_one=True):
    """Return eta_H, retaining exact rational arithmetic."""
    assert K >= 1 and H >= 0 and 1 < C < 2
    eta = C-1
    for j in range(1,H+1):
        M = ceil_fraction(2*C/eta)
        assert M >= 2
        numerator = 1 if numerator_one else 2**j
        eta = min(eta/2, F(numerator, 5**K*M**j))
    return eta


def bound(k, core_u, core_v, core_root, exact=True):
    m = m_from_k(k)
    H,K = m-core_u,k+core_v
    C = F(2**(H+1)*core_root,5**K)
    assert H >= 0 and K >= 1 and 1 < C < 2 and core_root % 5
    A = 1
    for j in range(1,H+1):
        A = 1+j*A
    # D_H = (4*5**K)**A / 4.
    # C*D_H = 2**(H+2*A-1) * core_root * 5**(K*(A-1)).
    E_coarse = K*(A-1)+certified_floor_log5_pow2_root(H+2*A-1,core_root)
    result = {
        'k':k,'m':m,'H':H,'K':K,'target':str(C),'A_H':A,
        'numerator_one_coarse_upper_e':E_coarse
    }
    if exact:
        eta_new = recurrence(C,K,H,True)
        eta_old = recurrence(C,K,H,False)
        assert eta_new <= eta_old
        E_new = floor_log5_fraction(C/eta_new-1)
        E_old = floor_log5_fraction(C/eta_old-1)
        assert E_old <= E_new <= E_coarse
        result.update(
            numerator_one_exact_upper_e=E_new,
            valid_stronger_recurrence_upper_e=E_old,
            eta_denominator_bits=eta_new.denominator.bit_length()
        )
    return result


def audit_smaller_set_objection():
    # The user's example really has only one factor of 2 in its numerator.
    S = {13}
    N,D = prod(p+1 for p in S),prod(S)
    h,j = len(S),2
    assert N == 14 and N % (2**j) != 0 and N % (2**h) == 0
    C,K,H = F(32,25),2,4
    eta0 = C-1
    M1 = ceil_fraction(2*C/eta0)
    eta1 = min(eta0/2,F(2,5**K*M1))
    M2 = ceil_fraction(2*C/eta1)
    eta2 = min(eta1/2,F(4,5**K*M2**2))
    assert abs(F(N,D)-C) >= eta1 >= eta2
    assert F(2**h,5**K*M2**h) >= F(2**j,5**K*M2**j)
    # The difference numerator is 2^h-divisible, not 2^j-divisible.
    diff_num = C.denominator*N-C.numerator*D
    assert diff_num % 2 == 0 and diff_num % 4 != 0
    return {
        'S':[13],'j':j,'h':h,'product_numerator':N,
        'actual_difference_numerator':diff_num,
        'original_smaller_set_induction_valid':True,
        'new_conservative_recurrence_adopted':True
    }


def audit_closed_form():
    for K in (1,4,7):
        D,A = 5**K,1
        for j in range(1,6):
            D = 5**K*4**j*D**j
            A = 1+j*A
            assert 4*D == (4*5**K)**A
    # Controls of logarithm certification against integer powers.
    for t,root in ((19,313),(331,13),(27406,13)):
        q = certified_floor_log5_pow2_root(t,root)
        assert 5**q <= 2**t*root < 5**(q+1)
    # The same factorial corollary survives: 2*log_5(2)<1.
    # Certify these constant inequalities by integer inequalities, not floats.
    assert 4 < 5
    for k in range(1,21):
        m = m_from_k(k)
        assert 2**m < 5**k < 2**(m+1)
    return True


def main():
    print(json.dumps({'smaller_set_audit':audit_smaller_set_objection()},indent=2))
    print('ORIGINAL_SMALLER_SET_INDUCTION_VALID')
    assert audit_closed_form()
    rows = [
        bound(5,4,0,13),
        bound(6,6,1,313),
        bound(7,2,0,3,exact=False)
    ]
    assert rows[0]['valid_stronger_recurrence_upper_e'] == 52417
    assert rows[1]['valid_stronger_recurrence_upper_e'] == 72346
    print(json.dumps({'conservative_gap_bounds':rows},indent=2))
    print('CONSERVATIVE_NUMERATOR_ONE_GAP_ACCEPTED')
    print('FIXED_K_STILL_BOUNDS_E_NO_UNIFORM_A_PROOF')


if __name__ == '__main__':
    main()

