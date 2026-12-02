#!/usr/bin/env python3
"""Exact arithmetic checks for divisor-chain no-carry bounds (not a proof by finite testing)."""
from fractions import Fraction as F
from math import isqrt, prod
from functools import lru_cache
import json

@lru_cache(None)
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def chi(k):
    assert k%2
    return 1 if k%8 in (1,7) else -1

def half(r,sign):
    return 2**r+sign*2**((r+1)//2)+1

def norm(n):
    return F(5**n,2**((5**n).bit_length()-1))

def max_parts(N):
    logs=[(5**i).bit_length()-1 for i in range(N+1)]
    dp=[0]*(N+1)
    # A split with a carry in any prefix can never be repaired by adding
    # positive parts. Thus the recurrence enumerates exactly no-carry splits.
    for x in range(1,N+1):
        dp[x]=max(1+dp[x-w] for w in range(1,x+1) if logs[w]+logs[x-w]==logs[x])
    # Independently enumerate all attainable floor sums by length, without
    # pruning carries until the end.
    reach=[{0:{0}}]+[{} for _ in range(N)]
    for x in range(1,N+1):
        for w in range(1,x+1):
            for k,vals in reach[x-w].items():
                reach[x].setdefault(k+1,set()).update(v+logs[w] for v in vals)
        assert dp[x]==max(k for k,vals in reach[x].items() if logs[x] in vals)
    return logs,dp

# All chains consist of proved primes. Each terminal prime is 3 or 2 mod 3;
# the odd-e branch already supplies 3 from the five source.
BAD={5:[41],7:[29],13:[53],17:[137],19:[229,23],23:[1013],29:[107367629],
     31:[8681],37:[149],41:[10169],43:[173],47:[3761],53:[15358129,1535813],
     59:[1181],61:[1709],67:[269],71:[569],73:[293],79:[317],
     83:[13063537,6531769,23],89:[1069,107],97:[389],101:[809],
     103:[41201],107:[857],109:[5669],127:[509],131:[269665073],
     137:[189061,94531,23633],139:[557],149:[1789,179]}

def check_bad(s,path):
    assert pow(2,2*s,path[0])==path[0]-1
    assert all(prime(p) and p not in (2,5) for p in path)
    assert all((p+1)%q==0 for p,q in zip(path,path[1:]))
    assert path[-1]==3 or path[-1]%3==2

def small_forest(s,roots,nodes,w):
    assert 2**(2*s)+1==5**w*prod(roots)
    assert all(prime(p) and p not in (2,5) for p in nodes)
    all_children=[]
    X=w;H=0
    for p,(h,t,cs) in nodes.items():
        assert p+1==2**h*5**t*prod(cs) and h>=1 and all(q<p for q in cs)
        all_children.extend(cs);X+=t;H+=h
    all_suppliers=roots+all_children
    assert len(set(all_suppliers))==len(all_suppliers) and set(all_suppliers)==set(nodes)
    abundance=prod((F(p+1,p) for p in nodes),start=F(1))
    assert abundance==F(2**H*5**X,2**(2*s)+1)
    return X,abundance

def main():
    logs,R=max_parts(100)
    signed=0; brackets=0; leaf_bounds=0
    # Regression of the signed quotient identity and strict brackets.
    for r in range(3,80,2):
        m=(r-1)//2;x=F(1,2**m)
        for k in range(3,22,2):
            M=(r*k-1)//2;y=F(1,2**M)
            assert y<=x**3/2
            quot=[]
            for eta in (-1,1):
                B,rem=divmod(half(r*k,eta*chi(k)),half(r,eta))
                assert rem==0 and B>1
                z=F(B,2**(r*k-r))
                assert z==F(1+eta*chi(k)*y+y*y/2,1+eta*x+x*x/2)
                assert 1-x<z<1/(1-x)
                assert (z>1)==(eta==-1)
                quot.append(B);signed+=1
            assert prod(quot)*(2**(2*r)+1)==2**(2*r*k)+1
            # For x<=1/4 the inverse of the negative quotient is larger
            # than the maximum path-product of pure leaves with odd h>=m+2.
            if m>=2:
                assert (1+x+x*x/2)*(1-2*x/3)>1+y+y*y/2
                leaf_bounds+=1
    # Check the integer lattice spacing used in all factors, using exact
    # extremal below-1 and above-2 normalizations.
    for X in range(1,101):
        Y=logs[X];d=F(1,2**(Y+1));T=norm(X)
        assert T<=2-2*d and T/(1-d)<=2
        for W in range(0,X+1):
            low=norm(W)/2
            assert low<=1-d
            brackets+=1
    # Exact certificates for forbidden exponent-prime divisors.
    expected={q for q in range(3,150,2) if prime(q)}-{3,11,113}
    assert set(BAD)==expected
    for q,path in BAD.items():check_bad(q,path)
    assert prime(58309) and pow(2,226,58309)==58308 and (58309+1)%49==0
    check_bad(9,[109,11,3]);check_bad(121,[3389])
    assert prime(13) and prime(2113) and pow(2,66,13)==12 and pow(2,66,2113)==2112
    assert 14%7==0 and 2114%7==0 and prime(7)
    # Strengthen the small-prime exclusions to BOTH e parities. Any
    # root p=2 mod3 in a 5-adic-valuation-one subsource forces another
    # such root: the product of ordinary roots is 1 mod3, and no root is 3.
    direct={q:path[0] for q,path in BAD.items() if len(path)==1 and q!=5}
    for q,p in direct.items():
        n=2**(2*q)+1
        assert prime(p) and p%3==2 and n%p==0
        assert n%5==0 and n%25!=0 and (n//5)%3==1 and n%3!=0
    # Square of a supplied ordinary prime or duplicate supplier.
    squares={53:([15358129,1535813],3),89:([1069,107],3),
             113:([58309],7),137:([189061,94531,23633],3),149:([1789,179],3)}
    for q,(path,r) in squares.items():
        assert pow(2,2*q,path[0])==path[0]-1 and all(prime(p) for p in path)
        assert all((p+1)%z==0 for p,z in zip(path,path[1:]))
        assert prime(r) and (path[-1]+1)%(r*r)==0
    assert prime(229) and prime(457) and all(pow(2,38,p)==p-1 for p in [229,457]) and 458%229==0
    path=[13063537,6531769,4057,2029]
    assert pow(2,166,path[0])==path[0]-1 and all(prime(p) for p in path)
    assert all((p+1)%z==0 for p,z in zip(path,path[1:]))
    assert (path[1]+1)%7==0 and (path[-1]+1)%7==0 and prime(7)
    all_parity=set(direct)|set(squares)|{19,83}
    assert all_parity=={q for q in range(3,150,2) if prime(q)}-{3,5,11}
    # Every mixed pair among 3,5,11 supplies 7 twice.
    for r,u,p,z in [(3,5,13,41),(3,11,13,2113),(5,11,41,2113)]:
        assert p!=z and prime(p) and prime(z) and pow(2,2*r*u,p)==p-1 and pow(2,2*r*u,z)==z-1
        assert (p+1)%7==0 and (z+1)%7==0
    # Powers 25,27,121 are eliminated for both parities by ordinary collisions.
    assert all(prime(p) and pow(2,50,p)==p-1 and (p+1)%3==0 for p in [41,101])
    path=[279073,139537]
    assert all(prime(p) for p in [13]+path) and all(pow(2,54,p)==p-1 for p in [13,path[0]])
    assert (path[0]+1)%path[1]==0 and (path[1]+1)%7==0 and 14%7==0
    assert prime(91961) and pow(2,242,91961)==91960 and 91962%9==0
    X3,F3=small_forest(3,[13],{13:(1,0,[7]),7:(3,0,[])},1)
    X5,F5=small_forest(5,[41],{41:(1,0,[3,7]),3:(2,0,[]),7:(3,0,[])},2)
    X9,F9=small_forest(9,[13,37,109],{13:(1,0,[7]),7:(3,0,[]),37:(1,0,[19]),19:(2,1,[]),109:(1,1,[11]),11:(2,0,[3]),3:(2,0,[])},1)
    X11,F11=small_forest(11,[397,2113],{397:(1,0,[199]),199:(3,2,[]),2113:(1,0,[7,151]),7:(3,0,[]),151:(3,0,[19]),19:(2,1,[])},1)
    assert (X3,X5,X9,X11)==(1,2,3,4) and norm(19)**2<min(F3,F5,F11)
    # If s is divisible by 3 or 11 and R2=2, X<=38. Check all
    # integer X in that interval with R2=2 and sufficient abundance.
    xs=[x for x in range(1,39) if R[x]==2 and norm(x)>min(F3,F5,F11)]
    assert max(xs)==32 and logs[32]==74
    assert R[20]==2 and logs[20]==46
    assert 2*(2*logs[20]+1)**2==17298
    print(json.dumps(dict(status='DIVISOR_CHAIN_CAP_EXACT_CONTROLS_ACCEPTED',
        signed_quotient_checks=signed,negative_half_leaf_checks=leaf_bounds,
        integer_spacing_checks=brackets,partition_dp_checked_through=100,
        excluded_prime_divisors=sorted(set(BAD)|{113}),
        repeated_and_mixed_exclusions_odd_e=[9,33,121],
        all_parity_excluded_prime_divisors=sorted(all_parity),
        all_parity_repeated_and_mixed_exclusions=[15,25,27,33,55,121],
        exact_source_controls={'3':{'X':X3,'F':str(F3)},'5':{'X':X5,'F':str(F5)},'9':{'X':X9,'F':str(F9)},'11':{'X':X11,'F':str(F11)}},
        anchored_R2_eq_2_transfer_candidates=xs,anchored_X_cap=max(xs),
        anchored_Y_cap=logs[32],anchored_composite_a_cap=2*(2*logs[32]+1)**2,
        X20_R2=R[20],X20_composite_a_cap=17298),indent=2,sort_keys=True))

if __name__=='__main__':main()
