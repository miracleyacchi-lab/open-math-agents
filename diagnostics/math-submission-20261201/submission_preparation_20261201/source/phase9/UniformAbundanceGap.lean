/- SPDX-License-Identifier: Apache-2.0 -/
import GrahamPenalties

/-!
# A rational gap uniform in the moving source exponent

If N/D is strictly below 2*m/(m+1), with natural N,m and positive
natural D, their positive gap is at least 1/(4*D^2).  The denominator
m+1 is not bounded in advance.  This applies to m=5^e and to m=2^a.
-/

namespace Erdos1052Phase6.UniformAbundanceGap

theorem numerator_lt_twice_denominator {N D m : ℕ}
    (hD : 0 < D) (hgap : N*(m+1) < 2*m*D) : N < 2*D := by
  by_contra h
  have hle : 2*D ≤ N := Nat.le_of_not_gt h
  have hmul := Nat.mul_le_mul_right (m+1) hle
  nlinarith

/-- A uniform bound for every positive rational gap to the moving
integer-source target. No bound on m is assumed. -/
theorem uniform_positive_gap {N D m : ℕ}
    (hD : 0 < D) (hgap : N*(m+1) < 2*m*D) :
    (1:ℚ)/(4*(D:ℚ)^2) ≤
      2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) := by
  have hd : 0 < (D:ℚ) := by exact_mod_cast hD
  have hd1 : 1 ≤ (D:ℚ) := by exact_mod_cast hD
  have hm : 0 ≤ (m:ℚ) := by exact_mod_cast Nat.zero_le m
  have hm1 : 0 < (m:ℚ)+1 := by linarith
  have hnd : N+1 ≤ 2*D := numerator_lt_twice_denominator hD hgap
  have hn : (N:ℚ)+1 ≤ 2*(D:ℚ) := by exact_mod_cast hnd
  have hnum_nat : N*(m+1)+1 ≤ 2*m*D := hgap
  have hnum' : (N:ℚ)*((m:ℚ)+1)+1 ≤ 2*(m:ℚ)*(D:ℚ) := by
    exact_mod_cast hnum_nat
  have hnum : (1:ℚ) ≤ 2*(m:ℚ)*(D:ℚ)-(N:ℚ)*((m:ℚ)+1) := by linarith
  have hden : 0 < (D:ℚ)*((m:ℚ)+1) := mul_pos hd hm1
  have hden4 : 0 < 4*(D:ℚ)^2 := by nlinarith [sq_pos_of_pos hd]
  have heq : 2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) =
      (2*(m:ℚ)*(D:ℚ)-(N:ℚ)*((m:ℚ)+1))/((D:ℚ)*((m:ℚ)+1)) := by
    field_simp
  by_cases hsmall : (m:ℚ)+1 ≤ 4*(D:ℚ)
  · have hden_le : (D:ℚ)*((m:ℚ)+1) ≤ 4*(D:ℚ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall hd.le]
    calc
      (1:ℚ)/(4*(D:ℚ)^2) ≤ 1/((D:ℚ)*((m:ℚ)+1)) :=
        (div_le_div_iff₀ hden4 hden).mpr (by simpa using hden_le)
      _ ≤ (2*(m:ℚ)*(D:ℚ)-(N:ℚ)*((m:ℚ)+1))/((D:ℚ)*((m:ℚ)+1)) :=
        (div_le_div_iff_of_pos_right hden).mpr hnum
      _ = _ := heq.symm
  · have htwo : 0 < 2*(D:ℚ) := by linarith
    have hleft : (1:ℚ)/(D:ℚ) ≤ 2-(N:ℚ)/(D:ℚ) := by
      calc
        (1:ℚ)/(D:ℚ) ≤ (2*(D:ℚ)-(N:ℚ))/(D:ℚ) :=
          (div_le_div_iff_of_pos_right hd).mpr (by linarith)
        _ = _ := by field_simp
    have hright : (2:ℚ)/((m:ℚ)+1) ≤ 1/(2*(D:ℚ)) :=
      (div_le_div_iff₀ hm1 htwo).mpr (by linarith)
    have htarget : 2*(m:ℚ)/((m:ℚ)+1) = 2-2/((m:ℚ)+1) := by
      field_simp
      ring
    have hsplit : (1:ℚ)/(D:ℚ)-1/(2*(D:ℚ)) = 1/(2*(D:ℚ)) := by
      field_simp
      ring
    have hhalf : (1:ℚ)/(2*(D:ℚ)) ≤
        2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) := by
      rw [htarget]
      linarith
    calc
      (1:ℚ)/(4*(D:ℚ)^2) ≤ 1/(2*(D:ℚ)) :=
        (div_le_div_iff₀ hden4 htwo).mpr (by nlinarith)
      _ ≤ _ := hhalf

/-- Convenient version with the strict rational inequality as input. -/
theorem uniform_positive_gap_of_div_lt {N D m : ℕ} (hD : 0 < D)
    (hgap : (N:ℚ)/(D:ℚ) < 2*(m:ℚ)/((m:ℚ)+1)) :
    (1:ℚ)/(4*(D:ℚ)^2) ≤
      2*(m:ℚ)/((m:ℚ)+1)-(N:ℚ)/(D:ℚ) := by
  have hd : 0 < (D:ℚ) := by exact_mod_cast hD
  have hm1 : 0 < (m:ℚ)+1 := by
    have : 0 ≤ (m:ℚ) := by exact_mod_cast Nat.zero_le m
    linarith
  apply uniform_positive_gap hD
  have hcross := (div_lt_div_iff₀ hd hm1).mp hgap
  exact_mod_cast hcross

#print axioms numerator_lt_twice_denominator
#print axioms uniform_positive_gap
#print axioms uniform_positive_gap_of_div_lt

end Erdos1052Phase6.UniformAbundanceGap
