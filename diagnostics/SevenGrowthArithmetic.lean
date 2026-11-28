import Mathlib

/-!
# Exact ceiling division needed by seven-slice tensor growth

The arithmetic assertions below are independent of every still-open
tangent spanning, border and cross-block existence obligation.
They are designed to be checked individually by the Lean kernel.
-/

namespace OMA.SevenSquareArithmetic

private lemma ceiling_between {n d q : ℕ}
    (hd : 0 < d) (hlo : d*q < n) (hhi : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  exact (not_le_of_gt hlo)
    ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

/-- Exact critical generic-rank lower bound in the even 7×m×m family,
for m=28+2t. This family is compatible with 7 extra points per 2-step. -/
theorem even_ceiling (t : ℕ) :
    7*(28+2*t)*(28+2*t) ⌈/⌉
      (7+(28+2*t)+(28+2*t)-2) = 90+7*t := by
  have hd : 7+(28+2*t)+(28+2*t)-2 = 61+4*t := by omega
  rw [hd]
  have hn : (61+4*t)*(89+7*t) <
      7*(28+2*t)*(28+2*t) := by nlinarith
  have hu : 7*(28+2*t)*(28+2*t) ≤
      (61+4*t)*(90+7*t) := by nlinarith
  convert ceiling_between (n:=7*(28+2*t)*(28+2*t))
    (d:=61+4*t) (q:=89+7*t) (by omega) hn (by convert hu using 1 <;> omega)
    using 1 <;> omega

/-- From m=85 onwards, the odd 7×m×m ceiling is also compatible
with seven extra points every 2-step. The exceptional jump 83→85
prevents extending this particular affine formula down to m=29. -/
theorem odd_large_ceiling (t : ℕ) :
    7*(85+2*t)*(85+2*t) ⌈/⌉
      (7+(85+2*t)+(85+2*t)-2) = 289+7*t := by
  have hd : 7+(85+2*t)+(85+2*t)-2 = 175+4*t := by omega
  rw [hd]
  have hn : (175+4*t)*(288+7*t) <
      7*(85+2*t)*(85+2*t) := by nlinarith
  have hu : 7*(85+2*t)*(85+2*t) ≤
      (175+4*t)*(289+7*t) := by nlinarith
  convert ceiling_between (n:=7*(85+2*t)*(85+2*t))
    (d:=175+4*t) (q:=288+7*t) (by omega) hn (by convert hu using 1 <;> omega)
    using 1 <;> omega

/-- The odd seed m=29 grows with the predicted 7-point step
through m=83 inclusive. At the next step (83→85) the ceiling
increases by only 6, requiring a separate bridging construction. -/
theorem odd_small_ceiling (t : ℕ) (ht : t ≤ 27) :
    7*(29+2*t)*(29+2*t) ⌈/⌉
      (7+(29+2*t)+(29+2*t)-2) = 94+7*t := by
  have hd : 7+(29+2*t)+(29+2*t)-2 = 63+4*t := by omega
  rw [hd]
  have hn : (63+4*t)*(93+7*t) <
      7*(29+2*t)*(29+2*t) := by nlinarith
  have hu : 7*(29+2*t)*(29+2*t) ≤
      (63+4*t)*(94+7*t) := by nlinarith
  convert ceiling_between (n:=7*(29+2*t)*(29+2*t))
    (d:=63+4*t) (q:=93+7*t) (by omega) hn (by convert hu using 1 <;> omega)
    using 1 <;> omega

#print axioms OMA.SevenSquareArithmetic.even_ceiling
#print axioms OMA.SevenSquareArithmetic.odd_large_ceiling
#print axioms OMA.SevenSquareArithmetic.odd_small_ceiling

end OMA.SevenSquareArithmetic
