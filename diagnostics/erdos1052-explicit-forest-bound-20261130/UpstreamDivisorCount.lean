/- SPDX-License-Identifier: Apache-2.0 -/
import FiveDivisorCount
import UnitaryNormalization

/-!
# Divisor-count leaf bounds for the literal upstream integer predicate

These wrappers use the previously checked normalization unchanged. The
sets in the conclusions are the original integer's actual source roots
and actual ordinary leaves.
-/

open Erdos1052Phase3
open Erdos1052Phase3.UnitaryNormalization

namespace Erdos1052Phase4.UnitaryDivisorCount

theorem upstream_odd_part_divisor_count_le_five_roots {n s v : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hv : Odd v) (he : n.factorization 5 = 2^s*v) :
    v.divisors.card ≤ (ordinaryFactors (5^(n.factorization 5)+1)).card := by
  have h := (exactData hn hr).odd_part_divisor_count_le_five_roots hv he
  simpa only [ExactData.fiveForest_roots] using h

theorem upstream_odd_part_divisor_count_le_five_leaves {n s v : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hv : Odd v) (he : n.factorization 5 = 2^s*v) :
    v.divisors.card ≤ (actualFiveLeaves n).card := by
  have h := (exactData hn hr).odd_part_divisor_count_le_five_leaves hv he
  simpa only [ExactData.L5, normalized_fiveLeaves_eq hn hr] using h

/-- The H2 structural refinement with the actual original prime support.
It is not the absolute dyadic-exponent bound requested by H2 itself. -/
theorem upstream_H2_three_add_odd_part_divisor_count_le_total_leaves {n s v : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he41 : 41 ≤ n.factorization 5) (h8 : ¬ 8 ∣ n.factorization 5)
    (hv : Odd v) (he : n.factorization 5 = 2^s*v) :
    3 + v.divisors.card ≤ (actualLeaves n).card := by
  have h := (exactData hn hr).three_add_odd_part_divisor_count_le_total_leaves
    (factorization_two_pos hn hr) (by omega) h8 hv he
  simpa only [ExactData.Ltotal, normalized_allLeaves_eq hn hr] using h

#print upstream_odd_part_divisor_count_le_five_roots
#print upstream_odd_part_divisor_count_le_five_leaves
#print upstream_H2_three_add_odd_part_divisor_count_le_total_leaves
#print axioms upstream_odd_part_divisor_count_le_five_roots
#print axioms upstream_odd_part_divisor_count_le_five_leaves
#print axioms upstream_H2_three_add_odd_part_divisor_count_le_total_leaves

end Erdos1052Phase4.UnitaryDivisorCount
