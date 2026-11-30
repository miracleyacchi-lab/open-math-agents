import Mathlib

namespace FourMarkThreePlaneAlgebra

/-- Algebraic form of a marked arm. -/
theorem arm (i u v w : ℂ) (h : u+i*v+i^2*w=0) :
    u = -i*v-i^2*w := by
  linear_combination h

/-- Algebraic form of an off-diagonal entry in the marked square. -/
theorem cross (i j u v w : ℂ) (hne : i ≠ j)
    (hi : u+i*v+i^2*w=0) (hj : u+j*v+j^2*w=0) :
    u=i*j*w ∧ v=-(i+j)*w := by
  have hp : (i-j)*(v+(i+j)*w)=0 := by
    linear_combination hi-hj
  have hv : v+(i+j)*w=0 :=
    (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  constructor
  · linear_combination hi-i*hv
  · linear_combination hv

theorem sample_count (d e : ℕ) :
    (8+d*e+(8*(d+e)+2)/3) + (4*(6+d+e))/3 = (4+d)*(4+e) := by
  have h : (4+d)*(4+e)=16+4*(d+e)+d*e := by ring
  rw [h]
  omega

theorem family_balance (t : ℕ) :
    (29+88*t)*((12+24*t)+(21+66*t)) =
      5*(9+24*t)*(21+66*t)+(12+24*t) := by ring

theorem family_budget (t : ℕ) :
    3*(5*(9+24*t)-(29+88*t))=4*(12+24*t) := by omega

end FourMarkThreePlaneAlgebra

#print axioms FourMarkThreePlaneAlgebra.arm
#print axioms FourMarkThreePlaneAlgebra.cross
#print axioms FourMarkThreePlaneAlgebra.sample_count
#print axioms FourMarkThreePlaneAlgebra.family_balance
#print axioms FourMarkThreePlaneAlgebra.family_budget
