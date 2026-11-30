#!/usr/bin/env python3
"""Propose nonnegative dual multipliers using SciPy; verify with separate exact verifier."""
from erdos1052_global_followup_verify import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
D=10**10;data={'scale':D,'cases':[]};spfs={};bases={};weights={}
for B,b,src,forced,forbid in expected_cases():
    if B not in spfs:spfs[B]=spf_table(B+1)
    s=spfs[B]
    if (B,b) not in bases:bases[B,b]=closures(B,b,s)
    G,ch=graph(B,b,set(src),set(forbid),s,bases[B,b]);keys=list(G);idx={p:i for i,p in enumerate(keys)}
    m=len(keys);A=lil_matrix((m,m));W=[]
    for p in keys:
        i=idx[p];A[i,i]=-1
        for q in ch[p]:A[idx[q],i]=1
        if p not in weights:weights[p]=ceil(D*log_upper(p))
        W.append(weights[p]+(2*D//B)*(int(p not in src)-len(ch[p])))
    r=linprog(-np.array(W,dtype=float)/D,A_ub=A.tocsr(),b_ub=np.zeros(m),bounds=[(int(p in forced),1) for p in keys],method='highs')
    assert r.success,(B,b,forbid,r.message)
    y={str(p):max(0,int(round(-r.ineqlin.marginals[idx[p]]*D))) for p in keys}
    data['cases'].append(dict(B=B,b=b,source=src,forced=forced,forbid=forbid,eligible=m,dual={p:v for p,v in y.items() if v}))
    print(B,b,forbid,flush=True)
Path(__file__).with_name('erdos1052_global_followup_certificate.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
