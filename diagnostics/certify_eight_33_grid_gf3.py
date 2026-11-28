"""Exact GF(3) verification and Lean data generation for the 8x33 grid."""
from pathlib import Path
import json
import sys
POINTS=json.loads(Path(__file__).with_name("eight_33_points.json").read_text())
def main():
    a,d,g,p=8,3,11,3
    r=2*g-1
    n=a*d*d
    width=a+2*d
    m=r*width
    A=[]
    for i in range(a):
        for j in range(d):
            for k in range(d):
                row=[0]*m
                for t,v in enumerate(POINTS):
                    assert len(v)==width and all(0<=x<p for x in v)
                    assert t==0 or (not any(v[a:a+d]) if t<g else not any(v[a+d:]))
                    x,y,z=v[i],v[a+j],v[a+d+k]
                    row[t*width+i]=y*z%p
                    row[t*width+a+j]=x*z%p
                    row[t*width+a+d+k]=x*y%p
                A.append(row)
    V=[row+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    piv=[]
    s=0
    for j in range(m):
        k=next((k for k in range(s,n) if V[k][j]),None)
        if k is None: continue
        V[s],V[k]=V[k],V[s]
        v=pow(V[s][j],-1,p)
        V[s]=[x*v%p for x in V[s]]
        for i in range(n):
            if i!=s and V[i][j]:
                c=V[i][j]
                V[i]=[(x-c*y)%p for x,y in zip(V[i],V[s])]
        piv.append(j)
        s+=1
        if s==n: break
    assert s==n
    B=[[0]*n for _ in range(m)]
    for i,j in enumerate(piv): B[j]=V[i][m:]
    for i in range(n):
        for j in range(n):
            assert sum(A[i][k]*B[k][j] for k in range(m))%p==(i==j)
    print("EIGHT_GRID_GF3_EXACT",n,m,n,"global terms",g*g,flush=True)
    if len(sys.argv)>1:
        points="#[\n"+",\n".join("  #["+", ".join(map(str,row))+"]" for row in POINTS)+"\n]"
        cert="#[\n"+",\n".join("  ("+", ".join(str(sum(2**i for i,x in enumerate(row) if x==v)) for v in (1,2))+")" for row in B)+"\n]"
        t=Path(__file__).with_name("EightThirtyThreeGridAudit.lean.in").read_text()
        Path(sys.argv[1]).write_text(t.replace("__POINTS__",points).replace("__CERT__",cert),encoding="utf-8")
if __name__=="__main__": main()
