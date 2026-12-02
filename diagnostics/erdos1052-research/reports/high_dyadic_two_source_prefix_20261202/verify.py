"""Independent recomputation: Eratosthenes, factor division, set closures,
reverse-leaf branching, h-major geometric tail, exact rational comparisons.
This verifies a finite upper-envelope certificate, NOT H2 itself.
"""
import json
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import prod,isqrt
from collections import Counter
j=json.loads(Path(__file__).with_name('verification.json').read_text())
B,C,M=j['B'],j['parent_cutoff'],j['leaf_cutoff']
fixed={3,79,157,313}
# independent Eratosthenes prime list
flags=bytearray(b'\1')*(C+2);flags[0:2]=b'\0\0'
for p in range(2,isqrt(C+1)+1):
 if flags[p]:flags[p*p:C+2:p]=b'\0'*(((C+1-p*p)//p)+1)
primes=[p for p in range(2,C+2) if flags[p]]
def fact(n):
 out=[]
 for p in primes:
  if p*p>n:break
  while n%p==0:out.append(p);n//=p
 if n>1:out.append(n)
 return out
def ch(n):return [q for q in fact(n+1) if q not in (2,5)]
L={};P={};first={}
for p in primes:
 if p>C or p in fixed or p%3!=1:continue
 cs=ch(p)
 if any(q not in L for q in cs) or len(cs)!=len(set(cs)):continue
 s=set();v={p};ok=True
 for q in cs:
  if s&L[q]:ok=False;break
  s|=L[q];v|=P[q]
 if not ok:continue
 L[p]=s or {p};P[p]=v
 if p>B:
  for q in cs:
   if q<=B:first.setdefault(q,p)
lo=[p for p in L if p<=B]
A=frozenset().union(*(L[p] for p in lo))
assert sorted(A)==j['leaves']
assert len(lo)==j['low_options']
V={p:prod((F(q+1,q) for q in P[p]),start=F(1)) for p in lo}
W={p:F(first.get(p,C+1)+1,first.get(p,C+1)-1) for p in lo}
# h-major exact prime-leaf calculation. For h beyond H all t pass the cutoff.
H=(M+1).bit_length()-1
leafhigh=[];S=F(0)
for h in range(1,H+1):
 t=0 if h%2 else 1
 while 2**h*5**t<=B+1:t+=2
 while 2**h*5**t<=M+1:
  p=2**h*5**t-1
  if fact(p)==[p]:leafhigh.append(p);S+=F(2,p+1)
  t+=2
 S+=F(2,2**h*5**t)*F(25,24)
for h in (H+1,H+2):
 t=0 if h%2 else 1
 S+=F(2,2**h*5**t)*F(25,24)*F(4,3)
assert sorted(leafhigh)==j['high_prime_leaves'] and S==F(j['high_leaf_sum'])
# A distinct recurrence on sets, branching on the greatest available leaf.
by={q:[p for p in lo if q in L[p]] for q in A}
@lru_cache(None)
def count(s):
 if not s:return 1
 q=max(s)
 return count(s-{q})+sum(count(s-L[p]) for p in by[q] if L[p]<=s)
@lru_cache(None)
def cap(s):
 if not s:return F(1)
 q=max(s)
 return max([cap(s-{q})]+[V[p]*W[p]*cap(s-L[p]) for p in by[q] if L[p]<=s])
assert count(A)==j['all_prefix_count']
fixedF=prod((F(p+1,p) for p in fixed),start=F(1))
beta=F(2**21+2,2**21+1)
need=(2-F(1,2**90))*(1-S)/beta
survivors=[];counts=Counter()
def go(s,f,w,rs):
 counts['nodes']+=1
 if f>=2 or w*cap(s)<need:
  counts['rejected_full_prefixes']+=count(s);return
 if not s:
  survivors.append((rs,f,w));return
 q=max(s)
 go(s-{q},f,w,rs)
 for p in by[q]:
  if L[p]<=s:go(s-L[p],f*V[p],w*V[p]*W[p],rs|{p})
go(A,fixedF,fixedF,frozenset())
assert len(survivors)==j['counts']['survive']
assert counts['rejected_full_prefixes']+len(survivors)==count(A)
forced=set.intersection(*(set(fixed).union(*(P[p] for p in rs)) for rs,_,_ in survivors))
assert sorted(forced)==j['forced_prefix_primes']
# Independent order calculation by enumeration of divisors of p-1.
groups={}
for p in primes:
 if p>B:break
 if p in (2,5):continue
 ds=sorted({d for k in range(1,isqrt(p-1)+1) if (p-1)%k==0 for d in (k,(p-1)//k)})
 o=next(d for d in ds if pow(5,d,p)==1)
 if o%16==8:groups.setdefault(o//8,set()).add(p)
assert len(groups)==len(j['five_source_order_rows'])
for row in j['five_source_order_rows']:
 m=row['m'];Q=set().union(*(v for d,v in groups.items() if m%d==0));assert sorted(Q)==row['mandatory']
 n=0
 for rs,f,w in survivors:
  if Q<=rs|{313} and w/prod((W[p] for p in Q-{313}),start=F(1))>=need:n+=1
 assert n==row['viable_prefixes']
 assert m==1 or m%3==0 or n==0
# Witness exact source-root labels at B and strictly interior transfer value.
z=j['witness'];rs=set(z['prefix_roots']);support=set(z['support'])
assert any(rs==s for s,_,_ in survivors)
assert support==set(fixed).union(*(P[p] for p in rs))
a,e,X,Y=z['a'],z['e'],z['X'],z['Y'];assert 2**Y<5**X<2**(Y+1)
for b,m,key in [(2,a,'small_binary_roots'),(5,e,'small_five_roots')]:
 assert [p for p in primes if 2<p<=B and p!=5 and pow(b,m,p)==p-1]==z[key]
T=F(5**X,2**Y);assert F(z['lower'])<T<F(z['upper'])
f5=prod((F(p+1,p) for p in z['five_prefix']),start=F(1))
f=prod((F(p+1,p) for p in support),start=F(1));assert f==F(z['Fprefix'])
w=f*prod((W[p] for p in rs),start=F(1));assert w*beta/(1-S)==F(z['upper_total'])
U2=w/f5*beta/(1-S);U5=f5/(1-S)
assert F(z['lower'])==max(f/f5*(1+F(1,2**95)),2/U5)
assert F(z['upper'])==min(U2,2/(f5*(1+F(1,5**41))))
print(json.dumps({'status':'INDEPENDENT_EXACT_PREFIX_CERTIFICATE_ACCEPTED','full_prefixes':count(A),'survivors':len(survivors),'reverse_search_nodes':counts['nodes'],'all_source_order_rows_agree':len(groups),'high_prime_leaf_count':len(leafhigh),'witness_strictly_interior':True},sort_keys=True,indent=2))
