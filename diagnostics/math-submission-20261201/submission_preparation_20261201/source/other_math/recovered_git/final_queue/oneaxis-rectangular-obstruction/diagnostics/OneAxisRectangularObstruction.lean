import Mathlib

/-!
# A dimension obstruction to naive one-axis tensor growth

If one extends an old a×b×c tangent witness to a×b×(c+1)
by padding every old third factor with a zero, then adds e new rank-one
points, the variation space seen by the newly added a×b slice has
dimension at most old + e*(a+b+1).

In the concrete 7×9×9 (25 old points) → 7×9×10 (27 total points)
attempt, that is 25 + 2*(7+9+1) = 59 < 63 = 7*9.
Therefore the zero-padded ansatz cannot be tangent-surjective.
This does NOT refute the conjectured generic rank 27 for 7×9×10;
it requires a different factor construction.
-/

namespace OMA.RectangularGrowthObstruction

/-- Necessary column count for any surjective linear map. -/
theorem finrank_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ)
    (h : Function.Surjective A.mulVec) : m ≤ n := by
  have hs : Function.Surjective A.mulVecLin := by
    simpa only [Matrix.coe_mulVecLin] using h
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  simpa using hd

/-- No 59-parameter matrix can span a 63-dimensional complex slice. -/
theorem no_fifty_nine_to_sixty_three
    (A : Matrix (Fin 63) (Fin 59) ℂ) :
    ¬ Function.Surjective A.mulVec := by
  intro h
  have hd := finrank_bound A h
  omega

/-- The 25 old points plus two new points have at most 59 relevant
variation parameters for the newly added 7×9 matrix slice. -/
theorem insufficient_growth_parameters :
    25 + 2*(7+9+1) < 7*9 := by
  decide

/-- For any old-count r, extra-count e, a, b, surjectivity of a map
factoring through the zero-padded one-slice parameters forces this
necessary dimension inequality. The hypothesis is a surjective map
from the ABSTRACT parameter space, not yet the tensor Jacobian. -/
theorem necessary_zero_padded_parameter_count
    (a b old extra : ℕ)
    (A : Matrix (Fin (a*b)) (Fin (old+extra*(a+b+1))) ℂ)
    (h : Function.Surjective A.mulVec) :
    a*b ≤ old+extra*(a+b+1) :=
  finrank_bound A h

/-- In particular, at least three new rank-one points are needed
for a zero-padded 7×9×9 base with 25 points, within this ansatz. -/
theorem at_least_three_new_points (extra : ℕ)
    (h : 7*9 ≤ 25+extra*(7+9+1)) :
    3 ≤ extra := by
  omega

/-- The predicted critical ranks differ by only two, so any
such three-new-point construction is not dimension-sharp. -/
theorem critical_rank_gap :
    7*9*9 ⌈/⌉ (7+9+9-2) = 25 ∧
    7*9*10 ⌈/⌉ (7+9+10-2) = 27 := by
  decide

#print axioms OMA.RectangularGrowthObstruction.finrank_bound
#print axioms OMA.RectangularGrowthObstruction.no_fifty_nine_to_sixty_three
#print axioms OMA.RectangularGrowthObstruction.necessary_zero_padded_parameter_count
#print axioms OMA.RectangularGrowthObstruction.at_least_three_new_points
end OMA.RectangularGrowthObstruction
