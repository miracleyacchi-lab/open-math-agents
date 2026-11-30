"""Strengthen conditional prefix bounds without a probable-prime assumption.
Use the exact pinned inputs from prefix_tree_20261130.zip. Every rejection
of a potential parent is a compositeness certificate (Fermat witness or
trial divisor); passing a test never asserts primality. Depth d recursively
bounds an arbitrary finite ascending chain, not just its first d vertices.
"""
from pathlib import Path
from hashlib import sha256
import sys
HERE=Path(__file__).resolve().parent
pins={'owner_chain.py':'faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285','prior_result.json':'2fe21772c2df064e05ea1cac76a21909d795602ee8a52f2cd9eb31f592d68fc1','owner_result.json':'94660766f1aa70078b6a92929f3262214665880cc5820731b873620b843b6a2d'}
for name,digest in pins.items():
    assert sha256((HERE/name).read_bytes()).hexdigest()==digest,name
DEPTH=int(sys.argv[1]) if len(sys.argv)>1 else 4
assert 1<=DEPTH<=8
sys.argv=[str(HERE/'owner_chain.py'),str(HERE/'prior_result.json')]
exec(compile((HERE/'owner_chain.py').read_text().split('upper=bound(B,front,rows,J')[0],str(HERE/'owner_chain.py'),'exec'))
old_path=path
counts={'trial':0,'fermat':0,'retained':0}
@lru_cache(None)
def admissible(n):
    assert n>10000
    if any(n%q==0 for q in small):
        counts['trial']+=1;return False
    if any(pow(b,n-1,n)!=1 for b in (2,3,5,7,11)):
        counts['fermat']+=1;return False
    counts['retained']+=1;return True
@lru_cache(None)
def path_at(p,d):
    if d==0:return F(p+1,p-1)
    z=F(C*p,C*p-2)
    for c in mults:
        if F(c*p,c*p-2)<=z:break
        s=c*p-1
        if admissible(s):z=max(z,path_at(s,d-1))
    return F(p+1,p)*z
@lru_cache(None)
def path(p):
    # Both the old and new bounds hold. Intersect them to ensure no regression.
    return min(old_path(p),path_at(p,DEPTH))
old_tail=tail
tail=[(p,min(w,up(path(p)-1))) for p,w in old_tail if admissible(p)]
assert len(tail)<=len(old_tail)
K=json.loads((HERE/'owner_result.json').read_text());D=json.loads((HERE/'deep_result.json').read_text())
closed={r['path'][0] for r in D['roots'] if r['status']=='closed'}
remaining=set(K['remaining'])-closed;assert len(remaining)==69
results=[]
for r,u,v,Q in rows:
    if r not in remaining:continue
    B1=B*F(r+1,r);assert B1<2
    N=max(r,int(B1/(2-B1)));FS=front-set(Q)|{r}
    assert 2*r*min(front)>M+1
    extra=[]
    for m,uu,vv in smooth:
        p=m*r-1
        if p>M:break
        if p>N and prime(p):extra.append((p,uu,vv,(r,)))
    U1=bound(B1,FS,rows+extra,N,A+u,E+v)
    old=F(next(x['upper'] for x in K['branches'] if x['p']==r))
    assert U1<=old
    results.append(dict(p=r,cutoff=N,upper=str(U1),gap=float(2-U1),old_upper=str(old),excluded=U1<2))
assert len(results)==69
print(json.dumps(dict(depth=DEPTH,counts=counts,old_tail=len(old_tail),new_tail=len(tail),prior_remaining=69,excluded=[r['p'] for r in results if r['excluded']],remaining=[r['p'] for r in results if not r['excluded']],results=results),indent=2))
