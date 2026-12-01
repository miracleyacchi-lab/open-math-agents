from fractions import Fraction as Q
from math import prod, isqrt
import json
C=10**12
assert 14*30**6*3**5*2 < 5*10**12  # after multiplying by 10
assert C < 2**41

def fac(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            n//=p; out[p]=out.get(p,0)+1
        p+=1 if p==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out

def source(n):
    roots=set(fac(n))-{2,5}
    seen=set(roots); todo=list(roots)
    while todo:
        p=todo.pop()
        for r,k in fac(p+1).items():
            if r in (2,5):continue
            assert k==1 and r not in seen
            seen.add(r);todo.append(r)
    return seen,roots

def F(S): return prod((Q(p+1,p) for p in S),start=Q(1))

def abstract_checks(b,m,T,S,X,Y):
    S=sorted(S); n=len(S)
    u=max(1,abs(X),abs(Y)).bit_length()
    d=(2*n+4).bit_length(); D=1+C*(u+1)+d
    f=F(S); assert T==(1+Q(1,b**m))*f and 1<T<2
    fp=Q(1);H=0;ct=0
    for j in range(n+1):
        gap=T/fp-1
        assert gap>0 and H+1<=D**j
        # Compare the power lower bound without constructing enormous 2^A.
        # For positive Fraction gap, denominator < 2^A guarantees it.
        A=C*(u+1)*(H+1)
        assert gap.denominator.bit_length()<=A
        if j<n:
            p=S[j];assert gap<=Q(2*n+3,p)
            assert p<=b**m+1
            assert p.bit_length()<=A+d
            fp*=Q(p+1,p);H+=p.bit_length()
        else:assert gap==Q(1,b**m)
        ct+=1
    assert m<D**(n+1)
    return {'vertices':n,'checks':ct,'D':D}

controls=[]
for a,e,P in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    s2,r2=source(2**a+1);s5,r5=source(5**e+1)
    assert s2.isdisjoint(s5) and s2|s5==set(P)
    X=fac(2**a+1).get(5,0)+sum(fac(p+1).get(5,0) for p in s2)
    Y=sum(fac(p+1).get(2,0) for p in s5)
    assert 2**Y<5**X<2**(Y+1) and 2*X<=Y<3*X
    t2=Q(5**X,2**Y);t5=Q(2**(Y+1),5**X)
    row2=abstract_checks(2,a,t2,s2,-Y,X)
    row5=abstract_checks(5,e,t5,s5,Y+1,-X)
    H2=sum(p.bit_length() for p in s2);H5=sum(p.bit_length() for p in s5)
    assert a<6+H2 and 2*e<1+H5
    controls.append(dict(a=a,e=e,X=X,Y=Y,binary=row2,five=row5))

# Exact cap-base and monotonicity cross-products. No logarithmic floats.
for n in range(1,513):
    q=n.bit_length(); E=128*n*(1+q)
    assert E+1<=2**(8+2*q)
    # Since RHS below 2^(n*(42+8+2*q)), no huge exponent needed.
    assert E-1>n*(42+8+2*q)
    assert (E+2)**n < 2*(E+1)**n
    for ell in (1,2,3,4,10,32,100,1000,100000):
        assert 1+C*(ell+1)+ell+3<=2**41*(ell+1)
        assert 1+C*(ell+3)+ell+4<=2**42*(ell+1)
# Separate elementary upper estimate, tested for every small integer prefix
# within the exact product <2 domain. These are arithmetic, not solutions.
from itertools import combinations
cnt=0
for n in range(1,6):
    for S in combinations((3,7,11,13,17,19,23,29,31,37,41,43),n):
        f=F(S)
        if f>=2:continue
        for j in range(n):
            g=f/F(S[:j])
            assert g-1<=Q(2*(n-j),S[j])
            cnt+=1
print(json.dumps({'source_controls':controls,'prefix_tail_checks':cnt,'cap_cases':512,'constant_checks':512*9*2,'status':'SOURCE_COUNT_ELEMENTARY_AUDIT_ACCEPTED'},indent=2))
