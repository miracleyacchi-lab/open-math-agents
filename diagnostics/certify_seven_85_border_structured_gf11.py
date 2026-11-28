"""Produce small exact GF(11) certificates for structured 85->87 boundary.
Each old point lies in a 5-by-5 grid cell; the quotient has 34 blocks
of 35 rows and 34 old columns, coupled by 77 new columns.
This is an exact integer computation, not a floating-point rank estimate.
"""
from pathlib import Path
import argparse
import numpy as np
from certify_seven_85_border_gf11 import reduce_arm, elim, actual_matrix

def right_inverse(A,p=11):
    n,m=A.shape
    V=np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1).astype(np.int64)
    piv=[]; r=0
    for c in range(m):
        ids=np.flatnonzero(V[r:,c])
        if not len(ids): continue
        k=r+ids[0];V[[r,k]]=V[[k,r]]
        V[r,:]=V[r,:]*pow(int(V[r,c]),-1,p)%p
        coeff=V[:,c].copy();coeff[r]=0
        V=(V-coeff[:,None]*V[r,:])%p
        piv.append(c);r+=1
        if r==n:break
    assert r==n
    X=np.zeros((m,n),dtype=np.int64)
    X[piv,:]=V[:,m:]
    assert np.array_equal(A@X%p,np.eye(n,dtype=int))
    return X

def certificate(seed=20261129,p=11):
    a=7;g=17;d=85;b=g*g;rng=np.random.default_rng(seed)
    ox=rng.integers(p,size=(b,a));oy=np.zeros((b,d),dtype=int);oz=oy.copy()
    for t in range(b):
        i,j=divmod(t,g)
        oy[t,5*i:5*i+5]=rng.integers(p,size=5)
        oz[t,5*j:5*j+5]=rng.integers(p,size=5)
    ny=rng.integers(p,size=(a,d));nz=rng.integers(p,size=(a,d))
    sy=np.arange(a);sz=rng.permutation(a)
    M=[];E=[];D=[];L=[];tails=[]
    for side,old,new,s in [(0,oz,nz,sy),(1,oy,ny,sz)]:
        for k in range(g):
            ids=np.array([t for t in range(b) if (t%g if side==0 else t//g)==k])
            B,C=reduce_arm(ox[ids],old[ids,5*k:5*k+5],new[:,5*k:5*k+5],s,p)
            if side:
                C=C.reshape(35,a,a+4)
                C[:,:,[a,a+1,a+2,a+3]]=C[:,:,[a+2,a+3,a,a+1]].copy()
                C=C.reshape(35,-1)
            r,Q=elim(B,np.eye(35,dtype=int),p)
            assert r==34 and Q.shape==(1,35)
            j=int(np.flatnonzero(Q[0])[0]);v=np.eye(35,dtype=int)[:,j]
            A=np.column_stack([v,B]);I=right_inverse(A,p)
            M.append(B);E.append(C);D.append(j);L.append(I);tails.append(I[0]@C%p)
    H=np.zeros((4*a,a*(a+4)),dtype=np.int64)
    for i in range(a):
        for j in range(2):
            for k in range(2):
                r=4*i+2*j+k
                for t in range(a):
                    Y=(1,sy[t])[j];Z=(1,sz[t])[k];c=t*(a+4)
                    H[r,c+i]=Y*Z%p
                    if i==t:H[r,c+a+j]=Z;H[r,c+a+2+k]=Y
    S=np.concatenate([np.array(tails),H])
    T=right_inverse(S,p)
    A=actual_matrix((ox,oy,oz,ny,nz,sy,sz),p)
    direct,_=elim(A,np.zeros((len(A),0),dtype=int),p)
    assert direct==2408 and A.shape==(2408,2423)
    print("STRUCTURED_GF11_FULL_RANK",34*34,62,1190,direct,flush=True)
    print("STRUCTURED_GF11_LOCAL_RIGHT_INVERSES_VERIFIED",len(L),flush=True)
    return dict(oldX=ox,oldY=np.array([oy[t,5*(t//g):5*(t//g)+5] for t in range(b)]),
        oldZ=np.array([oz[t,5*(t%g):5*(t%g)+5] for t in range(b)]),
        newY=ny,newZ=nz,slopeY=sy,slopeZ=sz,complement=D,
        inverse=np.array(L).reshape(34*35,35),resData=S[:34],resInverse=T,
        M=M,E=E,H=H,S=S)

def pack(row):
    return sum(int(v) << (4*i) for i,v in enumerate(row))

def array_decl(name,data):
    if np.ndim(data)==2:data=[pack(r) for r in data]
    return "private def "+name+" : Array ℕ := #[\n"+",\n".join("  "+str(int(v)) for v in data)+"\n]\n"

def generate(out,template):
    D=certificate()
    # Independently compare the formula convention used in the Lean template.
    for g in range(34):
        s=D["slopeY"] if g<17 else D["slopeZ"]
        axis=D["oldZ"] if g<17 else D["oldY"]
        new=D["newZ"] if g<17 else D["newY"]
        for r in range(35):
            i,k=divmod(r,5)
            for c in range(34):
                l=c%17;t=l*17+g if g<17 else (g-17)*17+l
                val=int(D["oldX"][t,i])*int(axis[t,k])*(-int(s[i]) if c<17 else 1)
                assert val%11==D["M"][g][r,c]
            for c in range(77):
                t,q=divmod(c,11);v=0;z=int(new[t,5*(g%17)+k])
                if q==i:v=(int(s[t])-int(s[i]))*z
                elif t==i and q==(7 if g<17 else 9):v=-int(s[i])*z
                elif t==i and q==(8 if g<17 else 10):v=z
                assert v%11==D["E"][g][r,c]
    data="\n".join(array_decl(k,D[k]) for k in ["oldX","oldY","oldZ","newY","newZ","slopeY","slopeZ","complement","inverse","resData","resInverse"])
    checks=[]
    for g in range(34):
        checks.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blockCheck{g} : ∀ i j : Fin 35,
    natDot 35 (rawAug {g} i.val) (fun k => rawL {g} k j.val) % 11 =
      (if i=j then 1 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem residualCheck{g} : ∀ j : Fin 77,
    natDot 35 (rawL {g} 0) (fun k => rawE {g} k j.val) % 11 = rawS {g} j.val := by
  decide +kernel
""")
    checks.append("""private theorem blockChecks (g : Group) : ∀ i j : Fin 35,
    natDot 35 (rawAug g.val i.val) (fun k => rawL g.val k j.val) % 11 =
      (if i=j then 1 else 0) := by
  fin_cases g
"""+ "\n".join("  · exact blockCheck"+str(g) for g in range(34)))
    checks.append("""private theorem residualChecks (g : Group) : ∀ j : Fin 77,
    natDot 35 (rawL g.val 0) (fun k => rawE g.val k j.val) % 11 = rawS g.val j.val := by
  fin_cases g
"""+ "\n".join("  · exact residualCheck"+str(g) for g in range(34)))
    # The residual inverse has 62 rows. Partition by row for small kernel goals.
    for i in range(62):
        checks.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem resInvCheck{i} : ∀ j : Fin 62,
    natDot 77 (rawS {i}) (fun k => rawT k j.val) % 11 =
      (if ({i} : Fin 62)=j then 1 else 0) := by
  decide +kernel
""")
    checks.append("""private theorem resInvChecks (i j : Fin 62) :
    natDot 77 (rawS i.val) (fun k => rawT k j.val) % 11 =
      (if i=j then 1 else 0) := by
  fin_cases i
"""+ "\n".join("  · exact resInvCheck"+str(i)+" j" for i in range(62)))
    s=Path(template).read_text(encoding="utf-8").replace("-- DATA",data).replace("-- CHECKS","\n\n".join(checks))
    # The symbolic ring/omega proof over large reducible arrays can exceed
    # the Lean timeout. Check precisely the same coefficient equalities in
    # small finite groups; no change to the quotient or arm proposition.
    coeff=[]
    for name, typ, lhs, rhs in [
        ("old_coeff_matches", "LocalOld", "P1", "P0"),
        ("new_coeff_matches", "New", "Q1", "Q0"),
    ]:
        raw="rawM" if typ=="LocalOld" else "rawE"
        for g in range(34):
            coeff.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem {name}_{g} : ∀ (j : {typ}) (r : LocalRow),
    {lhs} {g} j r - rowSlope {g} r * {rhs} {g} j r =
      ({raw} {g} r.val j.val : F) := by
  decide +kernel
""")
        coeff.append(f"""private theorem {name} (g : Group) (j : {typ}) (r : LocalRow) :
    {lhs} g j r - rowSlope g r * {rhs} g j r =
      ({raw} g.val r.val j.val : F) := by
  fin_cases g
"""+ "\n".join(f"  · exact {name}_{g} j r" for g in range(34)))
    start=s.index("private theorem old_coeff_matches ")
    end=s.index("/-- All 2380 original arm coordinates",start)
    s=s[:start]+"\n\n".join(coeff)+"\n\n"+s[end:]
    s=s.replace("  simp_rw [old_coeff_matches, new_coeff_matches]\n  exact hh",
        "  simp only [old_coeff_matches, new_coeff_matches]\n  exact hh")
    Path(out).write_text(s,encoding="utf-8")
    print("LEAN_STRUCTURED_CERTIFICATE_GENERATED",out,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--lean")
    ap.add_argument("--template",default="diagnostics/Border85StructuredTemplate.lean")
    a=ap.parse_args()
    if a.lean:generate(a.lean,a.template)
    else:certificate()
