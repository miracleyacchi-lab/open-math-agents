#!/usr/bin/env python3
"""Generate kernel-checkable Lean finite certificates for 4xm square seeds.

Usage: python3 diagnostics/generate_four_square_lean.py even-base /tmp/even.lean
Cases: even-base, even-border, odd-base, odd-border.
A complete exact modular right inverse is constructed from literal factors,
independently checked with A*B=I, then encoded as compact bit masks.
Lean recomputes the LITERAL Jacobian and product, one basis row at a time,
with 'decide +kernel'. The generator is untrusted.
"""
from __future__ import annotations
from pathlib import Path
import sys
from certify_four_square_all_seeds import (
    EVEN_BASE_BITS, EVEN_EXTRA_BITS, ODD_BASE, ODD_EXTRA,
    unpack_bits, tangent_rows, border_rows, verify_right_inverse,
)

def pack(vec, p):
    return sum(int(v)*p**i for i,v in enumerate(vec))

def factor_decls(name, factors, p):
    out=[]
    for label,vecs in zip(("X","Y","Z"), zip(*factors)):
        numbers=[pack(vec,p) for vec in vecs]
        out.append(
            f"private def {name}{label} : Array ℕ := #["
            + ", ".join(hex(v) for v in numbers) + "]"
        )
    return "\n".join(out)

def coeff_full(a,d,p):
    return f"""private def entry (row col : ℕ) : ℕ :=
  let i := row / {d*d}
  let j := (row / {d}) % {d}
  let k := row % {d}
  let t := col / {a+2*d}
  let s := col % {a+2*d}
  if s < {a} then
    if s=i then digit baseY t j * digit baseZ t k else 0
  else if s < {a+d} then
    if s-{a}=j then digit baseX t i * digit baseZ t k else 0
  else
    if s-{a+d}=k then digit baseX t i * digit baseY t j else 0
"""

def coeff_border(a,d,h,p,extra):
    m=d+h
    stride=a+2*m
    new_columns=extra*stride
    per_row=m*m-d*d
    return f"""private def entry (row col : ℕ) : ℕ :=
  let i := row / {per_row}
  let q := row % {per_row}
  let j := if q < {h*m} then q / {m} else {h}+(q-{h*m})/{h}
  let k := if q < {h*m} then q % {m} else (q-{h*m})%{h}
  if col < {new_columns} then
    let t := col / {stride}
    let s := col % {stride}
    if s < {a} then
      if s=i then digit extraY t j * digit extraZ t k else 0
    else if s < {a+m} then
      if s-{a}=j then digit extraX t i * digit extraZ t k else 0
    else
      if s-{a+m}=k then digit extraX t i * digit extraY t j else 0
  else
    let t := (col-{new_columns})/{2*h}
    let s := (col-{new_columns})%{2*h}
    if s < {h} then
      if j < {h} ∧ {h} ≤ k ∧ s=j then
        digit baseX t i * digit baseZ t (k-{h})
      else 0
    else
      if {h} ≤ j ∧ k < {h} ∧ s-{h}=k then
        digit baseX t i * digit baseY t (j-{h})
      else 0
"""

def verify_packed_jacobian(case: str, base, extra, reference, p: int, a: int, d: int):
    """Independently audit every coefficient described by the generated Lean
    'entry' function against the direct geometric tangent/border Jacobian.
    Generator-side arithmetic cannot replace Lean's kernel check.
    """
    isborder=case.endswith("-border")
    size=d+2 if isborder else d
    new_count=len(extra) if isborder else len(base)
    stride=a+2*size
    new_columns=new_count*stride
    left=extra if isborder else base

    def digit_at(points, index, part, coordinate):
        return points[index][part][coordinate]

    def generated_coeff(row: int, col: int) -> int:
        if isborder:
            width=size
            arm=width*width-d*d
            i=row//arm
            q=row%arm
            j=q//width if q<2*width else 2+(q-2*width)//2
            k=q%width if q<2*width else (q-2*width)%2
        else:
            i=row//(d*d)
            j=(row//d)%d
            k=row%d
        if col<new_columns:
            t=col//stride
            v=col%stride
            if v<a:
                return (int(v==i)*digit_at(left,t,1,j)*digit_at(left,t,2,k))%p
            if v<a+size:
                return (int(v-a==j)*digit_at(left,t,0,i)*digit_at(left,t,2,k))%p
            return (int(v-a-size==k)*digit_at(left,t,0,i)*digit_at(left,t,1,j))%p
        if not isborder:
            return 0
        z=col-new_columns
        t=z//4
        v=z%4
        if v<2:
            return (int(j<2 and 2<=k and v==j)
                    *digit_at(base,t,0,i)*digit_at(base,t,2,k-2))%p
        return (int(2<=j and k<2 and v-2==k)
                *digit_at(base,t,0,i)*digit_at(base,t,1,j-2))%p

    comparisons=0
    for row_id,reference_row in enumerate(reference):
        for col_id,expected in enumerate(reference_row):
            actual=generated_coeff(row_id,col_id)
            if actual!=expected:
                raise AssertionError(
                    f"{case}: coefficient mismatch at {row_id},{col_id}: "
                    f"generated={actual}, original={expected}")
            comparisons+=1
    print(f"PACKED_JACOBIAN_ENTRY_AUDIT {case} ({len(reference)}x"
          f"{len(reference[0])}) entries={comparisons}",flush=True)


def generated(case: str) -> str:
    even=case.startswith("even-")
    isborder=case.endswith("-border")
    p=2 if even else 3
    d=4 if even else 5
    a=4
    base=unpack_bits(EVEN_BASE_BITS,a,d) if even else ODD_BASE
    extra=unpack_bits(EVEN_EXTRA_BITS,a,d+2) if even else ODD_EXTRA
    matrix=border_rows(a,d,2,base,extra,p) if isborder else tangent_rows(a,d,d,base,p)
    n=len(matrix)
    m=len(matrix[0])
    B=verify_right_inverse(matrix,p,case,n,m)
    verify_packed_jacobian(case,base,extra,matrix,p,a,d)
    ones=[sum(1<<c for c in range(m) if B[c][r]==1) for r in range(n)]
    twos=[sum(1<<c for c in range(m) if B[c][r]==2) for r in range(n)]
    namespace=("Even" if even else "Odd")+("Border" if isborder else "Base")
    output=[
        "import Mathlib\n",
        f"/-! Exact {case} GF({p}) right-inverse with {n} rows and {m} columns. -/\n",
        "namespace OMA.FourSquare."+namespace+"\n",
        f"private def prime : ℕ := {p}\n",
        f"private def digit (a : Array ℕ) (t i : ℕ) : ℕ := ((a[t]?.getD 0) / ({p}^i)) % {p}\n",
        factor_decls("base",base,p),
        factor_decls("extra",extra,p),
        coeff_border(a,d,2,p,len(extra)) if isborder else coeff_full(a,d,p),
        "private def invOne : Array ℕ := #[\n"+",\n".join("  "+hex(v) for v in ones)+"\n]",
        "private def invTwo : Array ℕ := #[\n"+",\n".join("  "+hex(v) for v in twos)+"\n]",
        f"""private def A : Matrix (Fin {n}) (Fin {m}) (ZMod {p}) :=
  fun i j => (entry i.val j.val : ZMod {p})
private def B : Matrix (Fin {m}) (Fin {n}) (ZMod {p}) :=
  fun c r =>
    if (invOne[r.val]?.getD 0).testBit c.val then 1
    else if (invTwo[r.val]?.getD 0).testBit c.val then 2
    else 0
""",
    ]
    for i in range(n):
        output.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem row_{i} :
    ∀ j : Fin {n}, (A*B) ({i} : Fin {n}) j =
      if ({i} : Fin {n}) = j then 1 else 0 := by
  decide +kernel
""")
    output.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_modular_rows : A * B = 1 := by
  ext i j
  fin_cases i
""")
    output.extend(f"  · simpa only [Matrix.one_apply] using row_{i} j\n" for i in range(n))
    output.append(f"""
#print axioms OMA.FourSquare.{namespace}.all_modular_rows
end OMA.FourSquare.{namespace}
""")
    return "\n".join(output)

def main():
    if len(sys.argv)!=3:
        raise SystemExit("Usage: generate_four_square_lean.py CASE output.lean")
    case=sys.argv[1]
    if case not in {"even-base","even-border","odd-base","odd-border"}:
        raise SystemExit(f"Invalid case: {case}")
    code=generated(case)
    Path(sys.argv[2]).write_text(code,encoding="utf-8")
    print(f"FOUR_SQUARE_LEAN_CERT_GENERATED {case} {len(code)} bytes",flush=True)

if __name__=="__main__":
    main()
