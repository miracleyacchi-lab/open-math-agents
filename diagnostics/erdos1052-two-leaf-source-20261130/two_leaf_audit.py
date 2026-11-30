#!/usr/bin/env python3
"""Independent exact controls; the infinite-range proof is in two_leaf_audit.md."""
from pathlib import Path
from math import gcd
import importlib.util,json
ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('prior',ROOT/'support/source_completeness_probe.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)

def v(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
counts={'even_positive_factorization':0,'minus_three_factor':0,'four_step':0,'minus_five_exponent_factorization':0,'minus_eleven_witness':0}
for m in range(2,1001):
 x=1<<m
 plus=2*x*x+2*x+1;minus=2*x*x-2*x+1
 assert plus*minus==(1<<(4*m+2))+1 and gcd(plus,minus)==1
 assert (plus%5==0)!=(minus%5==0)
 if m>=3:
  c=1+v(2*m+1,5)
  assert 5**c<=5*(2*m+1)<minus<plus
 r=m%4
 if r==2:
  y=1<<(m//2);f=y*y+y+1;g=y*y-y+1
  assert plus%5 and plus+1==2*f*g
  assert f>1 and g>1 and gcd(f,g)==1 and gcd(f*g,10)==1
  counts['even_positive_factorization']+=1
 elif r==3:
  q=x*x-x+1
  assert minus%5 and minus+1==2*q and q%3==0 and q>3 and gcd(q,10)==1
  counts['minus_three_factor']+=1
 elif r==1:
  assert m>=5 and (x-32)%480==0
  ps=[plus]
  for multiplier in [2,2,10,2]:
   assert (ps[-1]+1)%multiplier==0
   ps.append((ps[-1]+1)//multiplier)
  assert all(p>1 and gcd(p,10)==1 for p in ps[1:])
  assert ps[-1]>3 and ps[-1]%3==0
  counts['four_step']+=1
 else:
  assert m>=4 and minus%5
  if m%5==0:
   y=1<<(m//5);q=x*x-x+1;f=y*y-y+1
   g=y**8+y**7-y**5-y**4-y**3+y+1
   assert q==f*g and f>1 and g>1 and gcd(q,10)==1
   counts['minus_five_exponent_factorization']+=1
  else:
   j={2:5,4:1,6:4,8:4}[m%10]
   assert j<m
   qs=[(x*x-x)//(1<<k)+1 for k in range(j+1)]
   assert minus+1==2*qs[0]
   assert all(q>1 and gcd(q,10)==1 for q in qs)
   assert all(qs[k]+1==2*qs[k+1] for k in range(j))
   assert qs[-1]>11 and qs[-1]%11==0
   counts['minus_eleven_witness']+=1
rows=[]
for a in range(1,121):
 r=mod.closure(a)
 if r is not None:
  rows.append({'a':a,'leaves':r['L'],'vertices':r['vertices'],'H':r['H'],'T':r['T']})
assert [r['a'] for r in rows if r['leaves']<=2]==[1,2,6,10]
result={'ok':True,'parameter_maximum':1000,'arithmetic_case_counts':counts,'source_ceiling':120,'collision_free_sources':rows,'two_leaf_sources':[1,2,6,10],'global_classification_proved_by':'mathematical argument in two_leaf_audit.md, not finite enumeration','original_h2_proved':False}
Path(__file__).with_name('two_leaf_audit_checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
