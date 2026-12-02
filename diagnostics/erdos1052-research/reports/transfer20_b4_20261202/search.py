"""Exact safe prefix enumeration for X=20,e=4 mod8. Only one-sided
composite tests, all stopped branches explicitly OPEN. No primality claimed
for admitted labels. Standard Python, integer arithmetic only."""
from collections import Counter
from functools import lru_cache
from math import prod,gcd
import json,sys,time
from pathlib import Path
X=20; Y=(5**X).bit_length()-1; C=626; BASE=(79,157,313); W0=1; H0=Y-6
A=(1<<(Y+1))*313; B=5**X*320
g=gcd(A,B); A//=g; B//=g
SMALL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
@lru_cache(500000)
def permitted(p):
    if p<=1 or p==5:return False
    if p in SMALL:return True
    if any(p%q==0 for q in SMALL):return False
    n=p-1;s=(n&-n).bit_length()-1;d=n>>s
    for a in (2,3,5,7):
        x=pow(a,d,p)
        if x in (1,p-1):continue
        for _ in range(s-1):
            x=x*x%p
            if x==p-1:break
        else:return False
    return True
@lru_cache(500000)
def root_ok(p):
    z=p-1;k=(z&-z).bit_length()-1
    return k>=3 and pow(5,4*(z>>k),p)==p-1
D_EXCL=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
def eok(e):return e>=41 and e%8==4 and all(e%(2*d)!=d for d in D_EXCL) and all(e%p for p in (11497,18013,11071))
def subsets(roots,cap):
    out=[(1,0)]
    for i,p in enumerate(roots):out += [(r*p,m|(1<<i)) for r,m in out if r*p<=cap]
    return out
def next_bounds(N,R,w,H,last):
    # T=A/B,F=N/R. Actual completion target T_e must strictly exceed F.
    d=A*R-B*N
    if d<=0:return None
    E=max(41,X+W0+w);E+=(4-E)%8
    z=5**E
    while z*d<=B*N or not eok(E):E+=8;z*=5**8
    LN,LD=A*z,B*(z+1)
    return max(last+1,B*N//d+1),H*LN*R//(LN*R-LD*N)

def main(mode,maxnodes,seconds):
    # mode=0 forbids 3 (binary owns it), mode=1 requires 3 in residual.
    # If 3 is in residual it must be the least vertex. Start from 3 with h=2.
    stack=[((),1,H0,0,1,1)] if mode==0 else [((3,),3,H0-2,0,4,3)]
    c=Counter(); maxcap=maxlabel=0; start=time.monotonic();survivors=[]
    ck=Path(__file__).with_name(f'checkpoint{mode}.json')
    if ck.exists():
        v=json.loads(ck.read_text());stack=[(tuple(r),l,h,w,N,R) for r,l,h,w,N,R in v['stack']];c=Counter(v['counts']);maxcap=int(v['maxcap']);maxlabel=int(v['maxlabel']);survivors=v['survivors']
    while stack:
        if c['nodes']>=maxnodes or (c['nodes']%512==0 and time.monotonic()-start>seconds):break
        roots,last,H,w,N,R=stack.pop();c['nodes']+=1
        if H==0:
            c['terminal']+=1;e=X+W0+w
            if eok(e) and C*R==5**e+1:survivors.append(dict(e=e,roots=roots))
            continue
        bound=next_bounds(N,R,w,H,last)
        if bound is None:c['upper']+=1;continue
        lo,cap=bound;maxcap=max(maxcap,cap)
        if cap<lo:c['empty_interval']+=1;continue
        if H==1:
            c['one_terminal']+=1
            # h=1 at final root. U is product of surviving old roots, m=R/U.
            D=2*C*R-5**(X+W0+w)
            if D<=0:continue
            Ubad=prod(p for p in roots if not root_ok(p))
            z=1;t=0
            while D*z<=C*R+1 and z<=(cap+1)//2:
                if (D*z-1)%C==0:
                    U=(D*z-1)//C
                    if U>0 and R%U==0 and gcd(U,Ubad)==1:
                        p=2*(R//U)*z-1;e=X+W0+w+t
                        if lo<=p<=cap and p not in BASE and eok(e) and permitted(p) and root_ok(p):
                            assert C*U*p==5**e+1
                            survivors.append(dict(e=e,last=p,U=U))
                z*=5;t+=1
            continue
        c['expanded']+=1; children=[]
        for m,mask in subsets(roots,(cap+1)//2):
            rest=tuple(q for i,q in enumerate(roots) if not mask>>i&1)
            for h in range(1,H): # if h=H>=2, last root has impossible h>=2
                z=m<<h
                if z>cap+1:break
                t=0
                while z-1<lo:z*=5;t+=1
                while z<=cap+1:
                    p=z-1
                    if p not in BASE and p not in (3,5) and p>1:
                        # A vertex p=2 mod3 must supply 3; its unique child
                        # 3 must still be unparented. If 3 in other source,
                        # no such ordinary vertex can be in residual.
                        if p%3==2 and m%3!=0:c['three_rule']+=1
                        else:
                            c['tested']+=1
                            if permitted(p):
                                R1=R//m*p;N1=(N<<h)*5**t
                                if A*R1<=B*N1:c['next_upper']+=1
                                else:
                                    if H-h==1:
                                        bad=prod(q for q in rest+(p,) if not root_ok(q))
                                        # At least 2*bad-1 for the last root, by unique supply.
                                        hi=next_bounds(N1,R1,w+t,1,p)[1]
                                        if 2*bad-1>hi:c['forced_parent']+=1;z*=5;t+=1;continue
                                    children.append((rest+(p,),p,H-h,w+t,N1,R1));maxlabel=max(maxlabel,p)
                            else:c['composite']+=1
                    z*=5;t+=1
        stack.extend(reversed(children));c['admitted']+=len(children)
    if stack:
        ck.write_text(json.dumps(dict(stack=stack,counts=dict(c),maxcap=maxcap,maxlabel=maxlabel,survivors=survivors)))
    elif ck.exists():ck.unlink()
    result=dict(status='OPEN_RESOURCE' if stack else ('OPEN_SURVIVORS' if survivors else 'CLOSED'),mode=mode,counts=dict(c),pending=len(stack),maxcap=str(maxcap),maxlabel=str(maxlabel),survivors=survivors)
    print(json.dumps(result,indent=2,sort_keys=True))
    return result
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
