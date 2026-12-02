import Mathlib

namespace FriedlandOvermarkedThree

/-- Arithmetic identity for the limiting marked kernel. -/
theorem residual_count (A k E : ℤ) :
    3 * (A + k) * (A + 2*k + E) -
      (A + 2*k) * ((A + k) + (A + 2*k + E) + 1) =
    (A + 2*k) * (A - 1) + E * (2*A + k) := by
  ring

/-- Exact denominator in the new perfect family. -/
theorem perfect_denominator (a m t : ℤ) :
    a + m*t + ((3*a-m)*t-a+2) - 2 = 3*a*t := by
  ring

/-- Critical width margin. -/
theorem critical_margin (a m t : ℤ) :
    (a-1)*(m*t-1) - ((3*a-m)*t-a+2) = a*(m-3)*t-1 := by
  ring

/-- Triple of the rank margin. Here m*c is three times the target rank. -/
theorem rank_margin (a m t : ℤ) :
    3*(a-1)*(m*t-1) - m*((3*a-m)*t-a+2) =
      m*(m-3)*t + m*(a-2) - 3*(a-1) := by
  ring

#print axioms residual_count
#print axioms perfect_denominator
#print axioms critical_margin
#print axioms rank_margin

end FriedlandOvermarkedThree
