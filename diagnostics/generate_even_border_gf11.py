#!/usr/bin/env python3
"""Generate kernel-checkable GF11 border certificates using packed row products.
The Python inverse and packed arrays are untrusted: Lean checks the actual
integer tensor derivative, radix identities, and every entry of AB=I mod11.
"""
from pathlib import Path
import sys
import numpy as np
from certify_seven_even_10_28 import border_factors, border_matrix, right_inverse
from certify_seven_odd_13_15_17_gf2 import critical

m=int(sys.argv[1])
assert m in (10,28)
d=m+2
r=critical(m)
n=28*(m+1)
stride=7+2*d
p=7*stride+4*r
ox,oy,oz,ny,nz,sy,sz=border_factors(m)
X=np.eye(7,dtype=np.int64)
Y=np.column_stack([np.ones(7,dtype=np.int64),sy,ny])
Z=np.column_stack([np.ones(7,dtype=np.int64),sz,nz])
A=np.zeros((n,p),dtype=np.int64)
rows=[(i,j,k) for i in range(7) for j in range(d)
      for k in range(d) if j<2 or k<2]
assert len(rows)==n
for q,(i,j,k) in enumerate(rows):
    for t in range(7):
        s=t*stride
        A[q,s+i]=Y[t,j]*Z[t,k]
        A[q,s+7+j]=X[t,i]*Z[t,k]
        A[q,s+7+d+k]=X[t,i]*Y[t,j]
    s=7*stride
    if j<2<=k: A[q,s+j::4]=ox[:,i]*oz[:,k-2]
    if k<2<=j: A[q,s+2+k::4]=ox[:,i]*oy[:,j-2]
assert np.array_equal(A%11,border_matrix(m))
B=right_inverse(A%11)
I=np.eye(n,dtype=np.int64)
AB=A@B
assert np.array_equal(AB%11,I)
assert np.all(AB>=I)
Q=(AB-I)//11
assert np.array_equal(11*Q+I,AB)
assert A.max()<128 and B.max()<16 and Q.max()<2**18
assert p*127*15<2**22
def pack(row,bits):
    return sum(int(v)<<(bits*i) for i,v in enumerate(row))
def arr(name,mat,bits):
    vals=[pack(row,bits) for row in mat]
    return ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
            f"private def {name} : Array ℕ := #[\n"+
            ",\n".join("  "+hex(v) for v in vals)+"\n]\n")
data="\n".join(arr(name,mat,bits) for name,mat,bits in (
    ("nx",X,4),("ny",Y,4),("nz",Z,4),("bx",ox,4),("bys",oy,4),("bz",oz,4),
    ("aWords",A,7),("bWords",B,4),("qWords",Q,18),("bWide",B,22),("qWide",Q,22)))
# Verify the very same packed row equation supplied to Lean, with Python integers.
bb=[pack(row,22) for row in B]
qq=[pack(row,22) for row in Q]
for i,row in enumerate(A):
    assert sum(int(v)*w for v,w in zip(row,bb))==11*qq[i]+(1<<(22*i))
print(f"GF11_PACKED_BORDER_EXACT width={m} rows={n} cols={p} products={n*n}",flush=True)

def blocks(name, size, typ, expr, width):
    starts=list(range(0,size,width))
    out=[]
    for a in starts:
        k=min(width,size-a)
        e=expr(f"({a}+i.val)")
        out.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem {name}{a} : ∀ i : Fin {k}, {e} := by
  decide +kernel
""")
    out.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem {name} (c : {typ}) : {expr('c.val')} := by
""")
    def tree(lo,hi,ind):
        if hi-lo==1:
            a=starts[lo];k=min(width,size-a)
            if a==0:
                return f"{ind}have h : c.val < {k} := by omega\n{ind}simpa using {name}0 ⟨c.val,h⟩\n"
            return (f"{ind}have h : c.val-{a} < {k} := by omega\n"
                    f"{ind}have he : {a}+(c.val-{a})=c.val := by omega\n"
                    f"{ind}simpa only [he] using {name}{a} ⟨c.val-{a},h⟩\n")
        mid=(lo+hi)//2;a=starts[mid]
        return f"{ind}by_cases h{a} : c.val < {a}\n{ind}·\n"+tree(lo,mid,ind+"  ")+f"{ind}·\n"+tree(mid,hi,ind+"  ")
    out.append(tree(0,len(starts),"  "))
    return "\n".join(out)
checks="\n".join([
    blocks("bWideEq",p,"Col",lambda c:f"wideB {c} = pack radix (rawB {c}) {n}",4),
    blocks("qWideEq",n,"Row",lambda c:f"wideQ {c} = pack radix (rawQ {c}) {n}",4),
    blocks("actionEq",n,"Row",lambda c:f"rowAction {c} = 11*wideQ {c} + radix^{c}",2),
    blocks("actualEq",n,"Row",lambda c:f"∀ j : Col, packedActual {c} j.val = (rawA {c} j.val : ℤ)",4),
])
here=Path(__file__).parent
source=(here/"EvenBorderGF11Head.lean.in").read_text(encoding="utf-8")+"\n"+(here/"EvenBorderGF11Tail.lean.in").read_text(encoding="utf-8")
source=source.replace("-- DATA",data).replace("-- CHECKS",checks)
for key,val in dict(M=m,D=d,R=r,N=n,P=p,ROWSTRIDE=4*m+4,LEFT=2*d,STRIDE=stride,OFFSET=7+d,NEWCOLS=7*stride).items():
    source=source.replace("__"+key+"__",str(val))
assert "__N__" not in source
Path(sys.argv[2]).write_text(source,encoding="utf-8")
print("GF11_PACKED_BORDER_LEAN_GENERATED",sys.argv[2],flush=True)
