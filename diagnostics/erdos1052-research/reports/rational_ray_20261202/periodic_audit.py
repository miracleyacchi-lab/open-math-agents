#!/usr/bin/env python3
"""Exact checks of periodic binary words and affine return-to-zero argument."""
from math import gcd
import json
words=returns=steps=0;max_period=max_return=0
for d in range(3,102,2):
    for a in range(1,d):
        if gcd(a,d)!=1:continue
        r=a;digits=[]
        while True:
            bit,r=divmod(2*r,d);digits.append(bit)
            if r==a:break
            assert len(digits)<d
        k=len(digits);assert int(''.join(map(str,digits)),2)*d==a*(2**k-1)
        # Rotate the word so its last digit is 1. This means a whole
        # period starts just after a gap endpoint and ends at another.
        j=digits.index(1)+1;bits=digits[j:]+digits[:j]
        assert bits[-1]==1
        last=0;gaps=[]
        for i,b in enumerate(bits,1):
            if b:gaps.append(i-last);last=i
        assert sum(gaps)==k
        M=2**k;B=sum(2**(k-i) for i,b in enumerate(bits,1) if b)
        words+=1;max_period=max(max_period,k)
        for p in (3,7,11,13,17):
            x=0
            for j in range(1,p+1):
                x=(M*x-B)%p
                if x==0:break
            assert x==0
            # Independently expand the entire sequence of repeated gaps.
            v=p
            for _ in range(j):
                for h in gaps:v=2**h*v-1;steps+=1
            assert v>p and v%p==0
            returns+=1;max_return=max(max_return,j)
print(json.dumps(dict(status='PERIODIC_BINARY_AFFINE_RETURN_ACCEPTED',words=words,returns=returns,steps=steps,max_period=max_period,max_return=max_return),indent=2,sort_keys=True))
