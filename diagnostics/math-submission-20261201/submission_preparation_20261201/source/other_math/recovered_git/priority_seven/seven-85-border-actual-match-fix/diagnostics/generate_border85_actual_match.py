#!/usr/bin/env python3
"""Generate a sparse exact entry-identification audit for the 85 border.
Only matching old blocks, shared short variables and the diagonal long
variation need numerical equality checks. Off-support zeros are symbolic.
The conditional exact_border_of_arms is NOT the final Border proof.
"""
from pathlib import Path
import argparse
from certify_seven_85_border_structured_gf11 import certificate,array_decl,generate
HERE=Path(__file__).parent
ap=argparse.ArgumentParser()
ap.add_argument("output")
ap.add_argument("--full",action="store_true")
args=ap.parse_args()
def strip_import(s):return s.removeprefix("import Mathlib\n")
base=(HERE/"Border85BlockAssembly.lean").read_text(encoding="utf-8")
group=(HERE/"Border85GroupedMatrix.lean").read_text(encoding="utf-8")
bridge=(HERE/"Border85FieldBridge.lean").read_text(encoding="utf-8")
template=(HERE/"Border85StructuredTemplate.lean").read_text(encoding="utf-8")
if args.full:
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/"structured.lean"
        generate(p,HERE/"Border85StructuredTemplate.lean")
        structured=p.read_text(encoding="utf-8")
else:
    D=certificate()
    data="\n".join(array_decl(k,D[k]) for k in [
        "oldX","oldY","oldZ","newY","newZ","slopeY","slopeZ",
        "complement","inverse","resData","resInverse"])
    prefix=template.split("-- CHECKS")[0].replace("-- DATA",data)
    coeff=template[template.index("private def rowSlope"):template.index("private theorem slope_bound")]
    structured=prefix+"\nprivate def H : Matrix Center New F := matrixOf 28 77 rawH\n"+coeff+"\nend OMA.Border85Blocks\n"
checks=[]
for g in range(34):
    for name,params,col in [
        ("oldMatch","(r : LocalRow) (l : Fin 2) (j : LocalOld)",f".inl ({g},j)"),
        ("newMatch","(r : LocalRow) (l : Fin 2) (j : New)",".inr (.inl j)"),
        ("longMatch","(r : LocalRow) (l : Fin 2)",f".inr (.inr ({g},r))")]:
        row=f".inl ({g},r,l)"
        checks.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem {name}{g} : ∀ {params},
    actualGrouped ({row}) ({col}) = proposedGrouped ({row}) ({col}) := by
  decide +kernel
""")
for name,params,col,argv in [
    ("oldMatch","(r : LocalRow) (l : Fin 2) (j : LocalOld)",".inl (g,j)","r l j"),
    ("newMatch","(r : LocalRow) (l : Fin 2) (j : New)",".inr (.inl j)","r l j"),
    ("longMatch","(r : LocalRow) (l : Fin 2)",".inr (.inr (g,r))","r l")]:
    row=".inl (g,r,l)"
    checks.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem {name} (g : Group) {params} :
    actualGrouped ({row}) ({col}) = proposedGrouped ({row}) ({col}) := by
  fin_cases g
"""+"\n".join(f"  · exact {name}{g} {argv}" for g in range(34)))
checks.append("""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem centerMatch : ∀ (i : Center) (j : New),
    actualGrouped (.inr i) (.inr (.inl j)) = proposedGrouped (.inr i) (.inr (.inl j)) := by
  decide +kernel
""")
tail=(HERE/"Border85ActualMatch.lean.in").read_text(encoding="utf-8").replace("-- MATCH_CHECKS","\n\n".join(checks))
source=base+"\n"+strip_import(group)+"\n"+strip_import(bridge)+"\n"+structured+"\n"+tail
if args.full:
    source+="""
namespace OMA.Border85Blocks
theorem exact_border_seven_eighty_five : OMA.BorderLinearBridge.Border 7 85 2 289 7 :=
  exact_border_of_arms concrete_arms_surjective
#print axioms exact_border_seven_eighty_five
end OMA.Border85Blocks
"""
Path(args.output).write_text(source,encoding="utf-8")
print("BORDER85_SPARSE_MATCH_LEAN_GENERATED",args.output,"full",args.full,flush=True)
