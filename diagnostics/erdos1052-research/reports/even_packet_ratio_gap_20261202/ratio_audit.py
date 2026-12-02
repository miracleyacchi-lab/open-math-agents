#!/usr/bin/env python3
from fractions import Fraction as F
from math import prod
import json

# Exact rational checks of the endpoints used in the paper proof.
# If R in (1-1/x, x/(x-1)), F=2^H*5^z/R.
# For a fixed H, all z <= lower or >= upper are excluded by monotonicity.
def bounds(x,H,z):
    v=F(2**H)*F(5)**z
    return v*F(x-1,x),v*F(x,x-1)

def check():
    rows=[]
    for b,h0,F0 in [(2,4,F(16,13)),(4,6,F(320,313))]:
        x=5**b; cap=2/F0
        for H,l in [(1,-1),(2,-1),(3,-2),(4,-2),(5,-3),(6,-3),(7,-4),(8,-4),(9,-4),(10,-5),(11,-5),(12,-6),(13,-6)]:
            lo,hi=bounds(x,H,l); assert hi<1
            upper=l+2 if H in (3,5,7,10,12) else l+1
            # H=3,5,7,10,12 have one intermediate shift.
            low,_=bounds(x,H,upper); assert low>cap
            rows.append(dict(b=b,H=H,low_shift=l,low_shift_upper=str(hi),high_shift=upper,high_shift_lower=str(low),cap=str(cap)))
    assert F(8,5)*F(24,25)>F(32,21)
    assert F(8,5)*F(24,25)>F(8,7)**3
    assert F(32,25)*F(24,25)>prod(F(p+1,p) for p in [19,23,29,31,37])
    assert F(32,25)*F(24,25)*F(25,24)==F(32,25)
    assert F(32,25)*F(25,24)==F(4,3)
    b4_lower=F(32,25)*F(624,625)
    assert b4_lower>F(8,7)*F(20,19)*F(24,23)
    assert b4_lower>F(16,13)*F(30,29)
    rplus=F(26,25)*(1-F(1,25*(25**2-1)))
    assert rplus>F(128,125)
    # Cyclotomic envelope, algebraic inequalities in the proof (finite regressions).
    for x in range(25,5001):
        S=F(1,x*(x*x-1));v=1+F(1,x)
        assert S<F(1,x*x)
        assert v/(1-S)<F(x,x-1)
        assert (1-S)/v>F(x-1,x)
    A=F(1024,625)*F(24,25);B=F(4096,3125)*F(24,25)
    assert A*A>F(13,8) and A*B>F(13,8) and B**3>F(13,8)
    # Exhaust all possible counts of low-cost positive squarefree packets.
    aggregate_cases=0
    for r in range(1,101):
        for n10 in range(2):
            for n12 in range(3):
                if n10+n12>r or (n10 and n12):continue
                assert 10*n10+12*n12+14*(r-n10-n12)>=14*r-4
                aggregate_cases+=1
    cases=[]
    for b,h0 in [(2,4),(4,6)]:
        for omega in range(1,9):
            r=2**(omega-1)-1
            extra=max(0,7*r-4) if b==2 else 0
            y=h0+7*(2**omega-1)+extra
            X=1
            while 5**X<2**y:X+=1
            assert 5**(X-1)<2**y<=5**X
            cases.append(dict(b=b,omega=omega,minY=y,minX=X))
    return dict(status='PACKET_RATIO_ENDPOINTS_ACCEPTED',endpoint_rows=rows,envelope_regressions=4976,aggregate_cases=aggregate_cases,thresholds=cases)
if __name__=='__main__':print(json.dumps(check(),indent=2,sort_keys=True))
