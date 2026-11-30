#!/usr/bin/env python3
"""Exact finite controls for the deficit-mass and diagonalization identities.
No claim of source-cost compression or the original H2 is made.
"""
from fractions import Fraction
from math import prod, gcd
from pathlib import Path
import importlib.util
import json

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('prior_source_probe',ROOT/'support/source_completeness_probe.py')
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

CASES=[(2,1,{3}),(6,1,{3,7,13}),(18,4,{3,7,11,13,19,37,79,109,157,313})]

def verify(row):
    trace=row['trace']
    a,e,c=row['a'],row['e'],row['c']
    S0=(1<<a)*5**(e-c)
    Q0=prod(trace[0]['frontier'])
    D0=trace[0]['delta']
    assert S0-Q0==D0 and S0>Q0
    assert Q0*2>S0
    Mprefix=1
    Fprefix=Fraction(1)
    survival=Fraction(1)
    rates=[]
    for old,new in zip(trace,trace[1:]):
        p=new['processed_prime'];M=new['M'];R=new['R']
        Q=prod(old['frontier']);D=old['delta']
        assert Q==Q0*Fprefix/Mprefix
        assert D==(S0-Q0*Fprefix)/Mprefix
        assert gcd(Q,D)==1
        rate=Fraction(R,D)
        # This formula eliminates the stopping multiplier entirely.
        assert rate==Q0*Fprefix/(p*(S0-Q0*Fprefix))
        if new['frontier']:
            assert 0<rate<1
            assert Fraction(1,p)<rate<=Fraction(3,p)
            assert rate/(1-rate)<=Fraction(3,p-3)<=Fraction(21,4*p)
            survival*=1-rate
            rates.append(rate)
        else:
            assert D==R==1 and rate==1
            last=p
        Mprefix*=M
        Fprefix*=Fraction(p+1,p)
    assert Mprefix==S0 and Fprefix==Fraction(S0,Q0)
    assert survival==Fraction(S0,(last+1)*D0)
    # For last leaf3, the exponential of the summed logarithmic mass is below2.
    assert last==3 and 1<=1/survival<2
    # Check simultaneous diagonalization by the prefix formulas over every step.
    assert sum(rates)<1 # weaker rational corollary of log-budget<log2<1
    return {'a':a,'e':e,'leaf_last':last,'deficit0':D0,'stop_target0':S0,
      'survival_product':[survival.numerator,survival.denominator],
      'exp_log_mass':[survival.denominator,survival.numerator],
      'rates':[[r.numerator,r.denominator] for r in rates],
      'source_diagonalization_checked':True}

rows=[verify(mod.two_source_deficit_control(a,e,P)) for a,e,P in CASES]
# Deficit factors are not source factors: an actual squarefree support can
# coexist with a third power of3 in the auxiliary deficit.
known=mod.two_source_deficit_control(*CASES[-1])
rec=next(x for x in known['trace'] if x['processed_prime']==37)
assert rec['delta']==2403==3**3*89
assert 3 in known['P'] and known['P'].count(3)==1
assert 3 not in rec['frontier'] and gcd(prod(rec['frontier']),rec['delta'])==1
# Arithmetic recurrence alone has arbitrarily large terminal charges.
# p here is deliberately not assumed prime: these are algebra-only controls.
relaxed=[]
for h,t in [(4,0),(2,39),(100,0),(1,100)]:
    M=2**h*5**t;p=M-1
    Q0=3*p;S0=4*M;D0=p+4
    assert S0-Q0==D0 and D0==M*1+3
    assert Fraction(3,D0)==Fraction(3,p+4)
    relaxed.append({'h':h,'t':t,'cost':h+2*t,'p':p,'rate':[3,p+4],
      'is_full_source_balance':False,'primality_not_assumed':True})
result={'exact_balance_controls':rows,'deficit_multiplicity_control':{'a':18,'e':4,'delta':2403,'factorization':{'3':3,'89':1},'ordinary3_multiplicity':1},'relaxed_algebra_controls':relaxed,'h2_proved':False,'compression_proved':False}
p=Path(__file__).with_name('defect_fraction_checks.json')
p.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'ok':True,'exact_cases':len(rows),'auxiliary_multiplicity_checked':True,'h2_proved':False,'compression_proved':False}))
