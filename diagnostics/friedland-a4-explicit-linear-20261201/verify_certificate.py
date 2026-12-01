#!/usr/bin/env python3
"""Exact standard-library arithmetic certificate for explicit 4xm×m points.
Checks the base GF(101) determinant and symbolic 6x5 cofactor polynomial.
The all-width conclusion additionally uses the theorem's paper induction.
NOT official Lean kernel acceptance.
"""
from itertools import permutations
X=((4,1,0,1),(2,4,2,0),(1,3,4,3),(4,0,4,0),(2,1,1,3))
Y=((1,2,1),(0,3,2),(3,3,4),(2,1,3),(4,4,4))
Z=((3,1,1),(0,0,1),(1,2,2),(3,4,4),(3,4,1))
BASE_COLS=(0,1,2,3,4,5,7,8,10,11,12,13,14,15,17,18,20,21,22,23,24,25,27,28,30,31,34,35,38,40,41,42,43,44,45,47)

def add(a,b):
 z=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
 while len(z)>1 and z[-1]==0:z.pop()
 return tuple(z)
def neg(a):return tuple(-v for v in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):z[i+j]+=v*w
 return tuple(z)
def prod(*factors):
 z=(1,)
 for f in factors:z=mul(z,f)
 return z
def scale(a,k):return tuple(k*v for v in a)
def det5(A):
 z=(0,)
 for perm in permutations(range(5)):
  v=prod(*(A[i][perm[i]] for i in range(5)))
  sign=(-1)**sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
  z=add(z,scale(v,sign))
 return z
def sum_polys(p):
 z=(0,)
 for v in p:z=add(z,v)
 return z
def cofactors(W):
 A=[[(X[t][2+a]*W[t][j],-X[t][a]*W[t][j]) for t in range(5)] for a in range(2) for j in range(3)]
 alpha=[scale(det5([A[j] for j in range(6) if j!=i]),(-1)**i) for i in range(6)]
 for t in range(5):
  assert sum_polys([mul(alpha[i],A[i][t]) for i in range(6)])==(0,)
 return alpha[:3],alpha[3:]
def poly_eval(a,h):
 s=0
 for v in a[::-1]:s=s*h+v
 return s
def base_det_mod101():
 p=101; A=[]
 for i in range(4):
  for j in range(3):
   for k in range(3):
    row=[]
    for t in range(5):
     row += [Y[t][j]*Z[t][k] if h==i else 0 for h in range(4)]
     row += [X[t][i]*Z[t][k] if h==j else 0 for h in range(3)]
     row += [X[t][i]*Y[t][j] if h==k else 0 for h in range(3)]
    A.append([row[h]%p for h in BASE_COLS])
 product=1
 for j in range(36):
  pivot=next((i for i in range(j,36) if A[i][j]),None)
  assert pivot is not None
  if j!=pivot:A[j],A[pivot]=A[pivot],A[j];product=-product
  q=A[j][j];product=product*q%p;inv=pow(q,-1,p)
  for i in range(j+1,36):
   v=A[i][j]*inv%p
   if v:
    for k in range(j+1,36):A[i][k]=(A[i][k]-v*A[j][k])%p
    A[i][j]=0
 return product%p

def main():
 assert base_det_mod101()==24
 Y0,Y1=cofactors(Y); Z0,Z1=cofactors(Z)
 determinant=sub(mul(Y0[0],Z1[0]),mul(Y1[0],Z0[0]))
 f1=(-1,1); q2=(-3,2,3); q4=(-1242,14007,-13291,-70291,7817)
 expected=scale(prod(f1,f1,f1,f1,q2,q4),-1536)
 assert determinant==expected
 values=[poly_eval(q4,h)%13 for h in range(13)]
 assert values==[6,11,10,4,12,6,2,8,11,3,7,12,12]
 assert all(v!=0 for v in values)
 for h in range(2,102): assert poly_eval(determinant,h)!=0
 print('A4_EXPLICIT_BASE_MINOR_MOD101_24')
 print('A4_EXPLICIT_COFACTOR_POLYNOMIAL_IDENTITY_EXACT')
 print('A4_EXPLICIT_QUARTIC_HAS_NO_ZERO_MOD13')
 print('PAPER_INDUCTION_REQUIRED_NOT_LEAN_ACCEPTANCE')
if __name__=='__main__':main()
