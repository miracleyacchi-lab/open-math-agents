/- SPDX-License-Identifier: Apache-2.0 -/
import GrahamPenaltyTail

/-!
# An explicit uniform tail modulus

At cutoff 2^(2n+8), the reciprocal tail and the total high-child internal
defect are at most 2^(-n). Every assertion is finite and quantified over
natural n; no analytic limit theorem is used.
-/

open scoped BigOperators

namespace Erdos1052Phase8.SmoothGridTail

theorem tail_numerator_le_power (n : ℕ) :
    2*(2*n+9)^2+4 ≤ 2^(n+8) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hexp : n+1+8 = (n+8)+1 := by omega
    have hpow : 2^(n+1+8) = 2^(n+8)*2 := by rw [hexp, pow_succ]
    rw [hpow]
    have hpoly : 2*(2*(n+1)+9)^2+4 + (8*n^2+56*n+86) =
        2*(2*(2*n+9)^2+4) := by ring
    omega

theorem tail_bound_at_modulus (n : ℕ) :
    (2*((2*n+8+1:ℕ):ℚ)^2+4)/(2:ℚ)^(2*n+8) ≤ 1/(2:ℚ)^n := by
  have hnum : 2*((2*n+8+1:ℕ):ℚ)^2+4 ≤ (2:ℚ)^(n+8) := by
    have h := tail_numerator_le_power n
    have hid : 2*n+8+1 = 2*n+9 := by omega
    rw [hid]
    exact_mod_cast h
  have hp : 0 < (2:ℚ)^(2*n+8) := by positivity
  have heq : (2:ℚ)^(n+8)/(2:ℚ)^(2*n+8) = 1/(2:ℚ)^n := by
    have he : 2*n+8 = (n+8)+n := by omega
    have hd : (2:ℚ)^(2*n+8) = (2:ℚ)^(n+8)*(2:ℚ)^n := by rw [he, pow_add]
    rw [hd]
    field_simp
  calc
    _ ≤ (2:ℚ)^(n+8)/(2:ℚ)^(2*n+8) := (div_le_div_iff_of_pos_right hp).mpr hnum
    _ = _ := heq

end Erdos1052Phase8.SmoothGridTail

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase8.SmoothGridTail
open Erdos1052Phase7.ExactAbundance

variable {a e : ℕ} {P : Finset ℕ}

theorem reciprocal_tail_explicit_modulus (E : ExactData a e P) (n : ℕ) :
    (∑ p ∈ P.filter (fun p => 2^(2*n+8) < p), (1:ℚ)/(p:ℚ)) ≤
      1/(2:ℚ)^n :=
  (E.reciprocal_tail_le_uniform_dyadic (2*n+8)).trans (tail_bound_at_modulus n)

theorem high_child_defect_explicit_modulus (E : ExactData a e P)
    (J : Finset ℕ) (hJ : J ⊆ P) (n : ℕ)
    (hlarge : ∀ p ∈ J, ∀ q ∈ E.allForest.children p, 2^(2*n+8) < q) :
    (∑ p ∈ J, E.allForest.grahamDefect p) ≤ 1/(2:ℚ)^n :=
  (E.high_child_defect_sum_le_uniform_dyadic J hJ (2*n+8) hlarge).trans
    (tail_bound_at_modulus n)

#print axioms reciprocal_tail_explicit_modulus
#print axioms high_child_defect_explicit_modulus

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Phase8.SmoothGridTail.tail_numerator_le_power
#print axioms Erdos1052Phase8.SmoothGridTail.tail_bound_at_modulus
