"""Independent certificate verifier. Standard Python; integer arithmetic only."""
import json
from pathlib import Path
P=101
records=json.loads(Path(__file__).with_name("four_mark_three_plane_certificates.json").read_text())
expected={"inner":66,"a01":29,"a10":19,"a02":25,"a11":53,"a20":56,"a03":34,"a12":67,"a21":62,"a30":65}
def det(A):
    A=[[x%P for x in row] for row in A]; result=1
    for i in range(len(A)):
        j=next(j for j in range(i,len(A)) if A[j][i])
        if i!=j: A[i],A[j]=A[j],A[i];result=-result
        p=A[i][i];result=result*p%P
        A[i]=[x*pow(p,-1,P)%P for x in A[i]]
        for j in range(i+1,len(A)):
            z=A[j][i];A[j]=[(x-z*y)%P for x,y in zip(A[j],A[i])]
    return result%P
def row(c,p,k):
    X,Y=c["X"],c["Y"];d,e=c["d"],c["e"]
    if c["inner"]:
        return [X[p][i]*Y[p][j]*(i*j,-i-j,1)[k] for i in range(4) for j in range(4) if i!=j]
    def plane(i,v):return ((-i,1,0),(-i*i,0,1))[v][k]
    return [X[p][i]*Y[p][4+j]*plane(i,v) for i in range(4) for j in range(e) for v in range(2)]+[X[p][4+j]*Y[p][i]*plane(i,v) for i in range(4) for j in range(d) for v in range(2)]
assert {c["name"] for c in records}==set(expected) and len(records)==10
for c in records:
    name=c["name"];n=12 if c["inner"] else 8*(c["d"]+c["e"])
    q=4 if c["inner"] else (n+2)//3
    assert len(c["X"])==len(c["Y"])==q
    assert len(set(c["rows"]))==len(c["rows"])==n
    assert all(0<=i<3*q for i in c["rows"])
    A=[row(c,i//3,i%3) for i in c["rows"]];B=c["B"]
    assert A==c["minor"] and len(B)==n and all(len(x)==n for x in B)
    assert det(A)==expected[name]
    assert all(sum(B[i][k]*A[k][j] for k in range(n))%P==int(i==j) for i in range(n) for j in range(n))
    print(name,n,det(A),"EXACT_INVERSE")
print("ALL_TEN_INTEGER_COEFFICIENT_MINORS_AND_MOD101_INVERSES_VERIFIED")
