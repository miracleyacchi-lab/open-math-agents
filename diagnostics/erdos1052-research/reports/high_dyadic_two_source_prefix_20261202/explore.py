from fractions import Fraction as F
from math import prod,isqrt
from functools import lru_cache
from collections import Counter
B=10000
fixed={3,79,157,313}
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
 if sp[p]==p:
  for q in range(p*p,B+2,p):
   if sp[q]==q:sp[q]=p

def children(n):
 v=[]
 while n>1:
  q=sp[n];v.append(q);n//=q
 return [q for q in v if q not in (2,5)]
cl={};masks={};values={};leaves=[]
for p in range(3,B+1,2):
 if sp[p]!=p or p in fixed or p%3!=1:continue
 ch=children(p+1)
 if len(ch)!=len(set(ch)) or any(q not in cl for q in ch):continue
 cs={p};m=0;v=F(p+1,p)
 for q in ch:
  if m&masks[q]:break
  m|=masks[q];cs|=cl[q];v*=values[q]
 else:
  if not ch:m=1<<len(leaves);leaves.append(p)
  cl[p]=cs;masks[p]=m;values[p]=v
print('leaves',leaves,'options',len(cl),'mask counts',Counter(masks.values()),flush=True)
bybit=[[(p,m,values[p]) for p,m in masks.items() if m>>i&1] for i in range(len(leaves))]
@lru_cache(None)
def count(m):
 if not m:return 1
 i=(m&-m).bit_length()-1
 return count(m^(1<<i))+sum(count(m^s) for _,s,_ in bybit[i] if s&m==s)
print('all prefixes',count((1<<len(leaves))-1),flush=True)
# max contribution for remaining leaves, allowing independent above-cutoff extension of each component
T=F(B+2,B)
@lru_cache(None)
def cap(m):
 if not m:return F(1)
 i=(m&-m).bit_length()-1
 return max([cap(m^(1<<i))]+[v*T*cap(m^s) for _,s,v in bybit[i] if s&m==s])
S=F(0)
for h in range(1,17):
 t=0 if h%2 else 1
 while 2**h*5**t<=B+1:t+=2
 S+=F(2,2**h*5**t)*F(25,24)
for h in (17,18):
 t=0 if h%2 else 1
 S+=F(2,2**h*5**t)*F(25,24)*F(4,3)
# beta large factor, source root for 3, no high ancestors of 3 except beta, fixed root 313
beta_cap=F(2**21+2,2**21+1)
# use lower bound R(2^20,41) > 2-2^-90 (5^-41 < 2^-95)
target=2-F(1,2**90)
needed=target*(1-S)/beta_cap
fixedF=prod((F(p+1,p) for p in fixed),start=F(1))
ct=Counter();examples=[];bestgap=None

def visit(m,f,w,ps):
 global bestgap
 ct['nodes']+=1
 if f>=2:ct['overshoot']+=1;return
 if w*cap(m)<needed:ct['under']+=1;return
 if not m:
  ct['survive']+=1
  if len(examples)<15:examples.append((ps,str(f),str(w),float(f),float(w/(1-S)*beta_cap)))
  return
 i=(m&-m).bit_length()-1
 visit(m^(1<<i),f,w,ps)
 for p,s,v in bybit[i]:
  if s&m==s:visit(m^s,f*v,w*v*T,ps+(p,))
visit((1<<len(leaves))-1,fixedF,fixedF,())
print('counts',ct,'S',S, 'max',float(fixedF*cap((1<<len(leaves))-1)/(1-S)*beta_cap),flush=True)
print('examples',examples,flush=True)
