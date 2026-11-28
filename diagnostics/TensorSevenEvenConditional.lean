import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2
import TensorSevenCrossUnimodular

/-!
A kernel-checkable interface for a=7 even square tensor growth.

The cross-sector hypothesis is handled by the integer 28x28 inverse in
TensorSevenCrossUnimodular. The 7x28x28 base and 812x829 border hypotheses
are not yet proved in Lean and remain explicit *assumptions to this lemma*.
They must be discharged by independently verified finite certificates before
a proof of the infinite family or the original Friedland conjecture is claimed.
-/

namespace TensorSevenEvenConditional

theorem cross :
    SixSliceTensor.CrossForGrowth 7 2 7 :=
  TensorSevenCrossUnimodular.witness

/-- Conditional infinite family: all seven-slice even squares, once
the finite 28-dimensional base and border certificates have been proved. -/
theorem even_family_of_base_and_border
    (hbase : SixSliceTensor.SpansForGrowth 7 28 28 90)
    (hborder : SixSliceTensor.BorderForGrowth 7 28 2 90 7)
    (t : ℕ) :
    SixSliceTensor.SpansForGrowth 7 (28+2*t) (28+2*t) (90+7*t) := by
  exact SixSliceTensor.seven_even_from_certificates t hbase hborder cross

#print axioms TensorSevenEvenConditional.even_family_of_base_and_border

end TensorSevenEvenConditional
