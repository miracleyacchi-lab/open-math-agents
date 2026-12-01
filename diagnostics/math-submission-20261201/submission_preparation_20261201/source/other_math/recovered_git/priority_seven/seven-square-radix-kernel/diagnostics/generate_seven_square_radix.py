#!/usr/bin/env python3
"""Generate square tangent proofs using the upstream accepted radix method.
Untrusted Python builds exact GF(2) inverses; Lean checks packed tensor products
and extracts their coefficients symbolically. No native_decide or added axioms.
"""
from pathlib import Path
import sys
from certify_seven_odd_13_15_17_gf2 import F13,F15,F17,full_rows
from certify_seven_eleven_full_rank_gf2 import BASE_X,BASE_Y,BASE_Z,NEW_X,NEW_Y,NEW_Z
from certify_seven_even_10_28 import base_factors

m=int(sys.argv[1])
n=7*m*m
r=(n+2*m+4)//(2*m+5)
stride=7+2*m
p=r*stride
F11=tuple(zip(BASE_X,(y<<2 for y in BASE_Y),(z<<2 for z in BASE_Z)))+tuple(zip(NEW_X,NEW_Y,NEW_Z))
# Independently found full GF(2) factors; inverse is rechecked below.
F7=[[15,74,41],[125,7,110],[126,17,73],[105,36,74],[49,116,101],[120,19,37],[7,71,43],[52,41,36],[72,98,3],[71,92,23],[32,4,75],[28,49,85],[76,27,62],[9,42,12],[99,39,8],[101,119,77],[12,5,68],[23,68,91],[60,105,31]]
F8=[[15,73,131],[115,219,46],[84,150,148],[50,152,78],[9,50,129],[112,118,230],[110,224,172],[117,200,212],[32,154,34],[62,48,222],[108,104,52],[12,145,170],[42,65,96],[73,51,177],[10,224,209],[59,14,218],[95,223,127],[74,129,172],[19,183,10],[79,210,26],[83,116,13],[116,96,77]]
f=base_factors(m) if m in (10,28) else {7:F7,8:F8,11:F11,13:F13,15:F15,17:F17}[m]
assert len(f)==r
rows=full_rows(m,f)
cols=[0]*p
for i,row in enumerate(rows):
    while row:
        b=row&-row
        cols[b.bit_length()-1] |= 1<<i
        row ^= b
piv={}
for c,col in enumerate(cols):
    v,mask=col,1<<c
    while v:
        k=v.bit_length()-1
        if k not in piv:
            piv[k]=(v,mask)
            break
        pv,pm=piv[k]
        v^=pv
        mask^=pm
    if len(piv)==n: break
assert len(piv)==n
invs=[]
for i in range(n):
    v,mask=1<<i,0
    while v:
        pv,pm=piv[v.bit_length()-1]
        v^=pv
        mask^=pm
    check=mask;out=0
    while check:
        b=check&-check
        out^=cols[b.bit_length()-1]
        check^=b
    assert out==1<<i
    invs.append(mask)
print(f"RADIX_INVERSE_EXACT m={m} rows={n} cols={p}",flush=True)

# A bit vector becomes a word whose base-eight digits are its individual bits.
def word(bits):return int(format(bits,"b"),8)
def arr(name,values):
    return "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate def "+name+" : Array ℕ := #[\n"+",\n".join("  "+hex(word(x)) for x in values)+"\n]\n"

template=Path(__file__).with_name("SevenSquareRadix.lean.in").read_text()
bits=((3*m+3+7)//8)*8
subs={"M":m,"M2":m*m,"R":r,"N":n,"D":2*n+1,"OFFSET":7+m,"STRIDE":stride,"BOUND":1029*r,"BITS":bits}
for k,v in subs.items():template=template.replace("__"+k+"__",str(v))
assert "__M__" not in template
s=[template,"namespace OMA.TangentRadixSquare\n"]
for name,values in zip(("X","Y","Z"),zip(*f)):s.append(arr(name,values))
s.append(arr("inverse",invs))
s.append(f"""private def words (a : Array ℕ) : Words := fun i => a[i]!
private def check (i : ℕ) : Prop :=
  verified (fastProduct (words X) (words Y) (words Z) inverse[i]! {r}) i
""")
width=4 if m>=28 else 8
starts=list(range(0,n,width))
for a in starts:
    k=min(width,n-a)
    s.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem group{a} : ∀ i : Fin {k}, check ({a}+i.val) := by
  unfold check verified
  decide +kernel
""")
s.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allChecks (c : Fin {n}) : check c.val := by
""")
def tree(lo,hi,ind):
    if hi-lo==1:
        a=starts[lo]; k=min(width,n-a)
        if not a:
            return f"{ind}have h : c.val < {k} := by omega\n{ind}simpa using group0 ⟨c.val,h⟩\n"
        return f"{ind}have h : c.val-{a} < {k} := by omega\n{ind}have he : {a}+(c.val-{a})=c.val := by omega\n{ind}simpa only [he] using group{a} ⟨c.val-{a},h⟩\n"
    mid=(lo+hi)//2;a=starts[mid]
    return f"{ind}by_cases h{a} : c.val < {a}\n{ind}·\n"+tree(lo,mid,ind+"  ")+f"{ind}·\n"+tree(mid,hi,ind+"  ")
s.append(tree(0,len(starts),"  "))
s.append(f"""theorem bounded_square :
    ∃ x : Fin {r} → Fin 7 → Fin {2*n+1}, ∃ y z : Fin {r} → Fin {m} → Fin {2*n+1},
      ∀ T : Fin 7 → Fin {m} → Fin {m} → ℂ, ∃ u : Fin {r} → Fin 7 → ℂ,
        ∃ v w : Fin {r} → Fin {m} → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
              ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
              ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  exact exactWitness (words X) (words Y) (words Z) (fun r => inverse[r.val]!) (fun r => allChecks r)
#print axioms bounded_square
end OMA.TangentRadixSquare
""")
Path(sys.argv[2]).write_text("\n".join(s),encoding="utf-8")
print("RADIX_LEAN_SOURCE_GENERATED",sys.argv[2],flush=True)
