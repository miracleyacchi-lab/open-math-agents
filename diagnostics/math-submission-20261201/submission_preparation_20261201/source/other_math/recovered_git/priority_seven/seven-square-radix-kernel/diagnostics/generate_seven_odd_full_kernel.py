#!/usr/bin/env python3
"""Generate Lean source for direct 7×m×m tangent certificates.
The generator is untrusted: Lean rechecks every column bit and right-inverse
column over GF(2) and proves the integer-to-complex transfer. No native_decide.
"""
import sys
from pathlib import Path
from certify_seven_odd_13_15_17_gf2 import F13, F15, F17, full_rows
from certify_seven_eleven_full_rank_gf2 import BASE_X, BASE_Y, BASE_Z, NEW_X, NEW_Y, NEW_Z
F11 = tuple(zip(BASE_X, (y << 2 for y in BASE_Y), (z << 2 for z in BASE_Z))) + tuple(zip(NEW_X, NEW_Y, NEW_Z))
m = int(sys.argv[1])
if m in (10,28):
    from certify_seven_even_10_28 import base_factors
    factors = base_factors(m)
else:
    factors = {11:F11, 13:F13, 15:F15, 17:F17}[m]
n = 7*m*m
d = 7+2*m
p = len(factors)*d
assert len(factors) == (n+d-3)//(d-2)
# Transpose independently computed rows, then eliminate columns while tracking
# exactly which original columns generate each pivot.
rows = full_rows(m, factors)
cols = [0]*p
for i, row in enumerate(rows):
    while row:
        bit = row & -row
        cols[bit.bit_length()-1] |= 1 << i
        row ^= bit
piv = {}
for c, col in enumerate(cols):
    v, mask = col, 1 << c
    while v:
        k = v.bit_length()-1
        if k not in piv:
            piv[k] = (v, mask)
            break
        pv, pm = piv[k]
        v ^= pv
        mask ^= pm
    if len(piv) == n:
        break
assert len(piv) == n
invs = []
for i in range(n):
    v, mask = 1 << i, 0
    while v:
        pv, pm = piv[v.bit_length()-1]
        v ^= pv
        mask ^= pm
    invs.append(mask)
for i, mask in enumerate(invs):
    out = 0
    while mask:
        bit = mask & -mask
        out ^= cols[bit.bit_length()-1]
        mask ^= bit
    assert out == 1 << i
print(f"RIGHT_INVERSE_RECOMPUTED m={m} rows={n} cols={p}", flush=True)

def array(name, values):
    return f"private def {name} : Array ℕ := #[\n  " + ",\n  ".join(hex(x) for x in values) + "\n]\n"

s = ["import Mathlib\n\nnamespace OMA.SevenOddFullKernel\n"]
for name, values in zip(("fx","fy","fz"),zip(*factors)):
    s.append(array(name,values))
s.append(f"""
private def b (a : Array ℕ) (t j : ℕ) : Bool :=
  (a[t]?.getD 0).testBit j

/-- Every column is an actual first derivative of a rank-one factor. -/
private def entry (r c : ℕ) : Bool :=
  let i := r / {m*m}
  let j := (r % {m*m}) / {m}
  let k := r % {m}
  let t := c / {d}
  let u := c % {d}
  if u < 7 then
    decide (u=i) && b fy t j && b fz t k
  else if u < {7+m} then
    decide (u-7=j) && b fx t i && b fz t k
  else
    decide (u-{7+m}=k) && b fx t i && b fy t j

""")
s.append(array("cols",cols))
s.append(array("inv",invs))
s.append(f"""private def action (mask : ℕ) : ℕ :=
  (List.range {p}).foldl
    (fun acc c => if mask.testBit c then Nat.xor acc (cols[c]?.getD 0) else acc) 0

""")

# Divide finite enumeration into small, separately checked pieces. Use a
# balanced case tree rather than hundreds of sequential omega hypotheses.
def make_blocks(kind, size, width, result, expression):
    starts=list(range(0,size,width))
    out=[]
    for a in starts:
        k=min(width,size-a)
        out.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem {kind}_block_{a} :
    ∀ z : Fin {k}, {expression(f'(z.val + {a})')} := by
  decide +kernel
""")
    out.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
{result} (c : Fin {size}) : {expression('c.val')} := by
""")
    def split(lo,hi,indent):
        if hi-lo==1:
            a=starts[lo]; k=min(width,size-a)
            if a==0:
                return f"{indent}have hr : c.val < {k} := by omega\n{indent}simpa using ({kind}_block_0 ⟨c.val,hr⟩)\n"
            return f"{indent}have hr : c.val - {a} < {k} := by omega\n{indent}have h := {kind}_block_{a} ⟨c.val - {a},hr⟩\n{indent}have he : c.val - {a} + {a} = c.val := by omega\n{indent}simpa only [he] using h\n"
        mid=(lo+hi)//2
        a=starts[mid]
        # Lean bullets with subgoals; indentation controls focus.
        return f"{indent}by_cases h{a} : c.val < {a}\n{indent}·\n"+split(lo,mid,indent+"  ")+f"{indent}·\n"+split(mid,hi,indent+"  ")
    out.append(split(0,len(starts),"  "))
    return "\n".join(out)
s.append(make_blocks("inverse",n,8,"private theorem inverse_all",lambda c:f"action (inv[{c}]?.getD 0) = 2 ^ {c}"))
s.append(make_blocks("entry",p,8,"theorem all_tangent_columns_match",lambda c:f"∀ r : Fin {n}, (cols[{c}]?.getD 0).testBit r.val = entry r.val {c}"))
tail = Path(__file__).with_name("SevenOddFullKernelTail.lean.in").read_text()
s.append(tail.replace("ROW_COUNT",str(n)).replace("COL_COUNT",str(p)))
Path(sys.argv[2]).write_text("\n".join(s),encoding="utf-8")
print("LEAN_CERTIFICATE_GENERATED",sys.argv[2], flush=True)
