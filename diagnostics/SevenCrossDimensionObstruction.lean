import Mathlib

/-!
# Linear dimension obstruction to a seven-slice width-2 cross-block

The issue is mathematical, not numerical: a fixed set of six rank-one
points has only 24 variation parameters in the two size-2 axes, whereas
a 7×2×2 target tensor has 28 independent coefficients.

This obstruction rules out an attempted one-step Cross(7,2,6) growth
argument. It does NOT rule out other constructions or prove the entire
generic-rank conjecture.
-/

namespace OMA.SevenCrossObstruction

/-- A 28-coordinate complex vector space cannot be the image of a
24-coordinate vector space under a linear map. -/
theorem no_28_by_24_surjection (A : Matrix (Fin 28) (Fin 24) ℂ) :
    ¬ Function.Surjective A.mulVec := by
  intro hs
  have hls : Function.Surjective A.mulVecLin := by
    simpa only [Matrix.coe_mulVecLin] using hs
  have hdim := LinearMap.finrank_le_finrank_of_surjective hls
  have h28 : Module.finrank ℂ (Fin 28 → ℂ) = 28 := by
    simp
  have h24 : Module.finrank ℂ (Fin 24 → ℂ) = 24 := by
    simp
  rw [h28, h24] at hdim
  omega

/-- The seven-slice critical ceiling changes by only six when passing
from 83 to 85, unlike the eventual seven-per-two-dimensions growth. -/
def critical7 (m : ℕ) : ℕ :=
  7*m*m ⌈/⌉ (7+2*m-2)

theorem critical_odd_transition :
    critical7 83 = 283 ∧ critical7 85 = 289 ∧ critical7 87 = 296 := by
  decide +kernel

#print axioms OMA.SevenCrossObstruction.no_28_by_24_surjection
#print axioms OMA.SevenCrossObstruction.critical_odd_transition

end OMA.SevenCrossObstruction
