from fractions import Fraction as F
from math import prod,isqrt
from functools import lru_cache
from collections import Counter
import json
B=10000; C=200000; M=10**10
fixed={3,79,157,313}
# SPF sieve, all descendants less than parent
sp=list(range(C+2))
for p in range(2,isqrt(C+1)+1):
 if sp[p]==p:
  for q in range(p*p,C+2,p):
   if sp[q]==q:sp[q]=p

def children(n):
 v=[]
 while n>1:
  q=sp[n];v.append(q);n//=q
 return [q for q in v if q not in (2,5)]
cl={};masks={};values={};leaves=[];minparent={};clhigh={};leaf_id={}
for p in range(3,C+1,2):
 if sp[p]!=p or p in fixed or p%3!=1:continue
 ch=children(p+1)
 if len(ch)!=len(set(ch)) or any(q not in clhigh for q in ch):continue
 m=0
 for q in ch:
  if m&clhigh[q]:break
  m|=clhigh[q]
 else:
  if not ch:
   leaf_id[p]=len(leaf_id);m=1<<leaf_id[p]
  clhigh[p]=m
  if p<=B:
   if not ch:leaves.append(p)
   cl[p]=frozenset([p]).union(*(cl[q] for q in ch));masks[p]=m
   values[p]=prod((F(q+1,q) for q in cl[p]),start=F(1))
  else:
   for q in ch:
    if q<=B and q not in minparent:minparent[q]=p
# all masks of low leaves (no missing index before B)
assert len(leaves)==sum(p<=B for p in leaf_id)
# Each low-root ancestor chain can only start at a high eligible direct parent.
# If no such parent <=C, use lower bound C+1. Removing exceptional beta may leave no parent (factor 1).
tails={p:F(minparent.get(p,C+1)+1,minparent.get(p,C+1)-1) for p in cl}
# Complete prime-leaf tail for p<=M, geometric bound for larger smooth leaves.
# Trial division up to sqrt(M), using SPF prime list.
smallpr=[p for p in range(2,isqrt(M)+1) if sp[p]==p]
def prime(n):
 if n<=C:return sp[n]==n and n>=2
 return all(n%q for q in smallpr if q*q<=n)
leafhigh=[];S=F(0)
# exact sum of 2/(p+1) for genuine eligible leaves in (B,M], plus all candidates beyond M.
# Parity restriction h+t odd mandatory for p>3.
T=0
while 2*5**T<=M+1:
 h=1 if T%2==0 else 2
 while 2**h*5**T<=B+1:h+=2
 while 2**h*5**T<=M+1:
  p=2**h*5**T-1
  if prime(p):
   leafhigh.append(p);S+=F(2,p+1)
  h+=2
 S+=F(8,3*2**h*5**T);T+=1
for t in (T,T+1):
 h=1 if t%2==0 else 2
 # all h allowed since 2*5**T > M+1
 S+=F(8,3*2**h*5**t)*F(25,24)
assert 0<S<1
allm=(1<<len(leaves))-1
bybit=[[(p,m,values[p]) for p,m in masks.items() if m>>i&1] for i in range(len(leaves))]
@lru_cache(None)
def count(m):
 if not m:return 1
 i=(m&-m).bit_length()-1
 return count(m^(1<<i))+sum(count(m^s) for _,s,_ in bybit[i] if s&m==s)
@lru_cache(None)
def cap(m):
 if not m:return F(1)
 i=(m&-m).bit_length()-1
 return max([cap(m^(1<<i))]+[v*tails[p]*cap(m^s) for p,s,v in bybit[i] if s&m==s])
beta_cap=F(2**21+2,2**21+1)
# e>=41, a>=2^20 => R(a,e)>2-2^-90, proved by 5^41>2^95 and a>95
assert 5**41>2**95
target=2-F(1,2**90)
needed=target*(1-S)/beta_cap
fixedF=prod((F(p+1,p) for p in fixed),start=F(1))
ct=Counter();survive=[];closed=Counter();
def visit(m,f,w,ps):
 ct['nodes']+=1
 if f>=2:ct['overshoot']+=1;closed['overshoot']+=count(m);return
 if w*cap(m)<needed:ct['under']+=1;closed['under']+=count(m);return
 if not m:
  ct['survive']+=1
  support=set(fixed).union(*(cl[p] for p in ps))
  survive.append((ps,f,w,support))
  return
 i=(m&-m).bit_length()-1
 visit(m^(1<<i),f,w,ps)
 for p,s,v in bybit[i]:
  if s&m==s:visit(m^s,f*v,w*v*tails[p],ps+(p,))
visit(allm,fixedF,fixedF,())
assert closed['overshoot']+closed['under']+ct['survive']==count(allm)
print('C',C,'M',M,'leaves',leaves,'high prime leaves',leafhigh,'S',float(S),'counts',ct,'covered',closed, 'total',count(allm),'max',float(fixedF*cap(allm)/(1-S)*beta_cap),flush=True)
print('forced', sorted(set.intersection(*(s for _,_,_,s in survive))) if survive else [],flush=True)
# orders of 5 for all ordinary primes <=B that can be five-source roots with e=4u odd u.
# exact order by factoring p-1, removing each prime factor if modular test gives 1

def order(base,p):
 n=p-1;k=n;fs=[]
 while n>1:
  z=sp[n];fs.append(z);n//=z
 for z in set(fs):
  while k%z==0 and pow(base,k//z,p)==1:k//=z
 assert pow(base,k,p)==1
 return k
packets={}
for p in range(3,B+1,2):
 if p==5 or sp[p]!=p:continue
 o=order(5,p)
 if o%8==0 and o%16!=0:packets.setdefault(o//8,set()).add(p)
# If u divisible by m, every prime in packet[m] must be a true five root.
# It must be a prefix root, and the complete fixed component cannot have another incoming source.
# For each m, calculate maximum tail of prefix candidates with every mandatory root of every divisor of m.
# This is a uniform obstruction on that e-divisibility branch (does NOT imply a universal cap).
rows=[]
for m in sorted(packets):
 mandatory=set().union(*(v for d,v in packets.items() if m%d==0))
 viable=0
 for ps,f,w,sup in survive:
  actual_prefix_roots=set(ps)|{313} # 3 is not source5
  if not mandatory<=actual_prefix_roots:continue
  z=w
  for p in mandatory-{313}:z/=tails[p]
  if z>=needed:viable+=1
 rows.append({'m':m,'mandatory':sorted(mandatory),'viable_prefixes':viable})
print('m rows',len(rows),'viable', [r for r in rows if r['viable_prefixes']>0],flush=True)
if survive:
 ps,f,w,s=survive[0]
 print('witness',ps,sorted(s),str(f),str(w/(1-S)*beta_cap),flush=True)
# Diagnostic: exact local source congruences for the first surviving prefix.
# These exponents are NOT asserted to be actual solutions.
if survive:
 a=2**33;u=20011;e=4*u
 assert prime(u)
 roots2=[p for p in range(3,B+1,2) if p!=5 and sp[p]==p and pow(2,a,p)==p-1]
 roots5=[p for p in range(3,B+1,2) if p!=5 and sp[p]==p and pow(5,e,p)==p-1]
 assert roots2==[] and roots5==[313]
 assert set(roots5)<=s and 313 not in {q for p in s for q in children(p+1)}
 D5prefix={313,157,79};D2prefix=s-D5prefix
 f5=prod((F(p+1,p) for p in D5prefix),start=F(1))
 f2=f/f5
 # Safe source-wise envelopes: permit every large leaf independently in both sources.
 # They deliberately overcount shared leaf possibilities, so are only necessary conditions.
 U2=(w/f5)*beta_cap/(1-S)
 U5=f5/(1-S)
 # Discrete transfer T=5^X/2^Y. Use a conservative exact bound on 1+2^-a.
 eps2=F(1,2**95);eps5=F(1,5**41)
 lo=max(f2*(1+eps2), F(2,1)/U5)
 hi=min(U2,F(2,1)/(f5*(1+eps5)))
 assert lo<hi
 # For a witness use an actual X and Y within the relaxed exact bounds.
 t2=0;h5=0
 for p in D2prefix:
  n=p+1
  while n%5==0:n//=5;t2+=1
 for p in D5prefix:
  n=p+1
  while n%2==0:n//=2;h5+=1
 for X in range(max(1,t2),10000):
  x=5**X;Y=x.bit_length()-1;Tval=F(x,2**Y)
  if Y>=h5 and lo<Tval<hi and X<=e:
   break
 else:raise AssertionError('no diagnostic transfer found')
 print('colored witness',{'a':a,'e':e,'roots2':roots2,'roots5':roots5,'X':X,'Y':Y,'prefix_t2':t2,'prefix_h5':h5,'T_interval':[float(lo),float(hi)],'T':float(Tval)},flush=True)

# Complete source-order conclusion for original H2: 3 cannot divide u=e/4.
assert all(row['m']%3==0 for row in rows if row['m']>1 and row['viable_prefixes']>0)
assert len(survive)>0 and lo<Tval<hi
# Explicit original H2 exponent-only filters for the relaxed witness.
assert a%6 not in (3,5) and a%10!=5 and a%14!=7
assert all(a%(2**(r+1))!=2**r for r in [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32])
assert e>=41 and e%8!=0
assert all(e%(2*d)!=d for d in [5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38])
assert all(e%q!=0 for q in [11497,18013,11071])
assert t2<=X<=e and h5<=Y<=a
result={
 'status':'EXACT_HIGH_DYADIC_PREFIX_CERTIFICATE_ACCEPTED',
 'B':B,'parent_cutoff':C,'leaf_cutoff':M,'leaves':leaves,'high_prime_leaves':sorted(leafhigh),
 'high_leaf_sum':str(S),'low_options':len(cl),'all_prefix_count':count(allm),
 'counts':dict(ct),'coverage':dict(closed),
 'forced_prefix_primes':sorted(set.intersection(*(z for _,_,_,z in survive))),
 'five_source_order_rows':rows,
 'witness':{'a':a,'e':e,'support':sorted(s),'prefix_roots':list(ps),'five_prefix':sorted(D5prefix),
 'X':X,'Y':Y,'prefix_t2':t2,'prefix_h5':h5,'T':str(Tval),'lower':str(lo),'upper':str(hi),
 'Fprefix':str(f),'upper_total':str(w/(1-S)*beta_cap),'small_binary_roots':roots2,'small_five_roots':roots5},
 'limitations':'Upper envelope and necessary constraints only. No actual unitary perfect number or proof of unbounded solutions. Original H2 open.'
}
from pathlib import Path
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
