"""Exploratory floating point; not a proof certificate."""
import math,sys
H=int(sys.argv[1]) if len(sys.argv)>1 else 100000
prime=bytearray(b'\x01')*(H+1);prime[:2]=b'\x00\x00'
for d in range(2,math.isqrt(H)+1):
 if prime[d]:prime[d*d:H+1:d]=b'\x00'*(((H-d*d)//d)+1)
cap=[0,1,4/7,1/7,11/14]
mult=[]
for u in range(1,(2*(H+1)).bit_length()+1):
 v=0
 while (m:=(1<<u)*5**v)<=2*(H+1):
  if (u+v)%2:mult.append(m)
  v+=1
mult.sort()
pot={};choice={}
for q in range(H,6,-1):
 if not prime[q] or q%3!=1:continue
 best=1/(q+1);bestm=0
 for m in mult:
  if 2/m<=best:break
  p=m*q-1;c=p%5
  if not c:continue
  if p<=H:
   if not prime[p]:continue
   x=(1+pot[p])/m
  else:x=(1+cap[c])/m
  if x>best:best,bestm=x,m
 assert best<=cap[q%5]+1e-12
 pot[q]=best;choice[q]=bestm
leaves=[]
for u in range(1,H.bit_length()+1):
 v=0
 while (q:=(1<<u)*5**v-1)<=H:
  if q>5 and prime[q] and (u+v)%2:leaves.append((q,u,v))
  v+=1
leaves.sort();product=4/3
for q,u,v in leaves:
 f=(q+1)/(q-pot[q]);product*=f
 if q<10000: print(q,u,v,'theta',pot[q],'first',choice[q],'factor',f,'product',product)
print('H',H,'leaf_count',len(leaves),'product_exploratory',product)
