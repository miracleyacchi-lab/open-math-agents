"""Actual integer cell matrix and exact right-inverse audit; no external packages."""
from itertools import product

def unit(n,i): return tuple(int(j==i) for j in range(n))

def base(d,e):
    p=(1,)*d; q=(1,)*e
    U=[(q,(1,0))]+[(unit(e,j),(0,1)) for j in range(1,e)]
    V=[(p,(1,0))]+[(unit(d,i),(1,1)) for i in range(1,d)]
    return 2,U,V

def extreme(d,e):
    return e,[(unit(e,j),unit(e,k)) for j in range(e) for k in range(e) if j!=k],[(unit(d,i),(1,)*e) for i in range(1,d)]

def reverse(d,e):
    k,U,V=extreme(e,d)
    return k,V,U

def assemble(d,e,u,v):
    blocks=[base(d,e)]+[extreme(d,e) for _ in range(u)]+[reverse(d,e) for _ in range(v)]
    a=sum(z[0] for z in blocks); U=[]; V=[]; off=0
    for l,uu,vv in blocks:
        U.extend((b,(0,)*off+c+(0,)*(a-off-l)) for b,c in uu)
        V.extend((x,(0,)*off+c+(0,)*(a-off-l)) for x,c in vv)
        off+=l
    assert U[0][1]==V[0][1] and U[0][0]==(1,)*e and V[0][0]==(1,)*d
    return a,U,V

def matrix(d,e,a,U,V):
    rows=[]
    for i,j,k in product(range(d),range(e),range(a)):
        rows.append([int(i==h)*b[j]*c[k] for b,c in U for h in range(d)]
                   +[int(j==h)*x[i]*c[k] for x,c in V for h in range(e)]
                   +[int(k==h) for h in range(a)])
    return rows

def exact_right_inverse(A):
    m,n=len(A),len(A[0]); M=[row[:]+[int(i==j) for j in range(m)] for i,row in enumerate(A)]
    piv=[]
    for j in range(n):
        i=len(piv); k=next((k for k in range(i,m) if abs(M[k][j])==1),None)
        if k is None: continue
        M[i],M[k]=M[k],M[i]; p=M[i][j]
        if p==-1: M[i]=[-x for x in M[i]]
        for k in range(m):
            if k!=i and M[k][j]:
                f=M[k][j]; M[k]=[x-f*y for x,y in zip(M[k],M[i])]
        piv.append(j)
        if len(piv)==m: break
    assert len(piv)==m,(m,n,len(piv))
    B=[[0]*m for _ in range(n)]
    for i,j in enumerate(piv): B[j]=M[i][n:]
    for i,row in enumerate(A):
        out=[0]*m
        for j,x in enumerate(row):
            if x:
                for k,y in enumerate(B[j]): out[k]+=x*y
        assert out==[int(i==j) for j in range(m)]
    return m,n,m*m

if __name__=='__main__':
    total=0
    for d,e,u,v in [(2,2,1,0),(2,2,0,1),(2,3,1,0),(2,3,1,1),(2,3,1,3),(3,2,2,1),(3,3,1,0),(4,5,1,0),(5,4,0,1),(3,5,1,1),(5,5,1,1),(7,3,1,0)]:
        a,U,V=assemble(d,e,u,v); G,H=len(U),len(V); b,c=d*G,e*H
        assert a+b+c-2==a*d*e
        assert a*b*c==G*H*(a+b+c-2)
        m,n,checks=exact_right_inverse(matrix(d,e,a,U,V)); total+=checks
        print(f'd={d} e={e} u={u} v={v}: format={a}x{b}x{c} rank={G*H}; local={m}x{n}; AB=I entries={checks}')
    for a in range(4,10001):
        if a%2==0: b,c=a+2,2*a
        else: b,c=sorted((2*a+8,3*a-6))
        assert a<=b<c<(a-1)*(b-1)
        assert (a*b*c)%(a+b+c-2)==0
    print('EXACT_INTEGER_RIGHT_INVERSE_CHECKS',total)
    print('STRICT_RECTANGLE_ARITHMETIC_OK a=4..10000')
