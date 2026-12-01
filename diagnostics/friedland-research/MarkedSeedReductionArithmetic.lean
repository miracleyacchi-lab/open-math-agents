import Mathlib

/-! Arithmetic lemmas for the marked-frame seed reduction. Untested candidate;
these statements do not formalize the actual rank-one gluing argument. -/
namespace FriedlandMarkedSeedReduction

theorem residual_decomposition (n m a b : ℤ) :
    n*a*b - m*(a+b+n-2) =
      (n-2)*m*(m-1) + (n-1)*m*((a-m)+(b-m)) + n*(a-m)*(b-m) := by
  ring

theorem arm_residual (n j : ℤ) :
    j*(n-1) - n*(j-1) = n-j := by
  ring

theorem perfect_family (n a b c : ℤ) (hc : c = (n-1)*b-a+2) :
    n*(a*b*c) = (a*c)*(a+b+c-2) := by
  rw [hc]
  ring

theorem perfect_deficit (n a b c : ℤ) (hc : c = (n-1)*b-a+2) :
    n*(a*b) - a*c = a*(a+b-2) := by
  rw [hc]
  ring

end FriedlandMarkedSeedReduction
#print axioms FriedlandMarkedSeedReduction.residual_decomposition
#print axioms FriedlandMarkedSeedReduction.arm_residual
#print axioms FriedlandMarkedSeedReduction.perfect_family
#print axioms FriedlandMarkedSeedReduction.perfect_deficit
