import Mathlib

/-!
# Exact equivalences from the upstream Border type's sum axes to the
packed 280×303 matrix's Fin 11 axes.

These are coordinate-preserving bijections, not arbitrary permutations.
They supply the missing link between the full GF(2) certificate and
the literal Sum-indexed Border polynomial in the upstream reduction.
-/

namespace OMA.SevenNineBorderAxes

private abbrev Axis := Fin 2 ⊕ Fin 9

private abbrev RowsSum :=
  Fin 7 × ((Fin 2 × Axis) ⊕ (Fin 9 × Fin 2))
private abbrev RowsFin :=
  Fin 7 × ((Fin 2 × Fin 11) ⊕ (Fin 9 × Fin 2))

private abbrev ColsSum :=
  (Fin 7 × (Fin 7 ⊕ (Axis ⊕ Axis))) ⊕
    (Fin 25 × (Fin 2 ⊕ Fin 2))
private abbrev ColsFin :=
  (Fin 7 × (Fin 7 ⊕ (Fin 11 ⊕ Fin 11))) ⊕
    (Fin 25 × (Fin 2 ⊕ Fin 2))

def axis : Axis ≃ Fin 11 := finSumFinEquiv

def rowAxis : RowsSum ≃ RowsFin :=
  (Equiv.refl (Fin 7)).prodCongr
    (((Equiv.refl (Fin 2)).prodCongr axis).sumCongr
      (Equiv.refl (Fin 9 × Fin 2)))

def colAxis : ColsSum ≃ ColsFin :=
  (((Equiv.refl (Fin 7)).prodCongr
      ((Equiv.refl (Fin 7)).sumCongr (axis.sumCongr axis))).sumCongr
      (Equiv.refl (Fin 25 × (Fin 2 ⊕ Fin 2))))

/-- The exact Sum-style boundary rows of the parent Border, without
duplicating any (new,new) row. -/
theorem row_axis_surjective : Function.Surjective rowAxis := rowAxis.surjective

/-- Every tangent variation column of the parent Border is carried
to the packed Fin 11 indexing exactly once. -/
theorem col_axis_injective : Function.Injective colAxis := colAxis.injective

#print axioms OMA.SevenNineBorderAxes.rowAxis
#print axioms OMA.SevenNineBorderAxes.colAxis
#print axioms OMA.SevenNineBorderAxes.row_axis_surjective
#print axioms OMA.SevenNineBorderAxes.col_axis_injective

end OMA.SevenNineBorderAxes
