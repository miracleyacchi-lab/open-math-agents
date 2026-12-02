"""Independent exact verification of selected algebraic reductions.
Uses SymPy for integer factorization and polynomial squarefree decomposition.
Not a complete solver of the number-field S-unit equations.
"""
import itertools, json, math
import sympy as s

X=s.Symbol('x'); rows=0; c_negative=0; slope_mix=0; elementary=0; residue_rows=0
for b,lim in [(2,31),(5,15)]:
    for m in range(1,lim):
        N=b**m+1; fs=s.factorint(N)
        assert math.prod(int(p)**int(e) for p,e in fs.items())==N
        for k in range(2,min(4,len(fs))+1):
            for ps0 in itertools.combinations(sorted(fs),k):
                ps=list(map(int,ps0)); R=N//math.prod(ps)
                for H in range(1,min(6,m)+1):
                    U=b**H; c=m-k*H; D=b**max(0,-c)
                    for signs in ([0]*k,[1]*k,[i%2 for i in range(k)]):
                        qs=[p//U+sign for p,sign in zip(ps,signs)]
                        F=s.Poly(D*R*math.prod(q+(p-q*U)*X for q,p in zip(qs,ps))-b**max(0,c),X)
                        assert F.degree()==k and F.eval(s.Rational(1,U))==s.Rational(D,U**k)
                        assert F.sqf_part().degree()>=2
                        c_negative+=c<0; rows+=1; slope_mix+=signs==[i%2 for i in range(k)]
                    if min(ps)>=U and all((p-ps[0])%U==0 for p in ps):
                        residue_rows+=1
                        C=(max(ps)+U-1)//U
                        assert 0<=c and b**c<=R*C**k
                        if b==2:
                            root,is_power=s.integer_nthroot(R,k)
                            if is_power:
                                t=0; d=k
                                while d%2==0: d//=2; t+=1
                                assert H<=t+(k*(int(root)*C*2**t+1)).bit_length()-1
                                if H>t+1:
                                    V=2**(H-t)
                                    eps=1 if (int(root)*ps[0]-1)%V==0 else -1
                                    assert eps==1 or k%2==0
                                    assert all((int(root)*p-eps)%V==0 for p in ps)
                                    js=[(int(root)*p-eps)//V for p in ps]
                                    assert min(js)>=1 and sum(js)%V==0 and V<=sum(js)
                                elementary+=1
expected=json.load(open('verification.json'))['counts']
assert (rows,c_negative,slope_mix,residue_rows,elementary)==tuple(expected[k] for k in ('source_forms','negative_c','mixed_slope_signs','common_residue_controls','square_cofactor_source_controls'))
print(json.dumps({'status':'PASS','independent_source_forms':rows,'negative_c':c_negative,'mixed_slope_signs':slope_mix,'common_residue_controls':residue_rows,'power_cofactor_controls':elementary,'scope':'Exact symbolic/arithmetical regression; no numerical S-unit solver or Lean acceptance.'},indent=2,sort_keys=True))
