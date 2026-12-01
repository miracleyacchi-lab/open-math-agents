/- SPDX-License-Identifier: Apache-2.0 -/
import SmallExponentExclusion
import UnitaryNormalization
import Mathlib.Tactic.NormNum.Prime

/-!
# The binary exponent of an H2 solution is at least fourteen

The finite prefix is excluded using exact source supply, repeated ordinary
factors, and unique parents. No graph-count, compression, or exponent upper
bound is used. The phase-3 files are imported unchanged.
-/

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem exclude_a_three (E : ExactData a e P) : a ≠ 3 := by
  intro ha
  subst a
  exact E.ordinary_not_sq_source (by norm_num [Ordinary] : Ordinary 3) (by norm_num)

theorem not_seventeen_dvd_binary_source (E : ExactData a e P) : ¬ 17 ∣ 2^a+1 := by
  intro hd
  have h17 : 17 ∈ P := E.source_mem (by norm_num [Ordinary]) hd
  exact E.ordinary_not_sq_successor h17 (by norm_num [Ordinary] : Ordinary 3)
    (by norm_num)

theorem exclude_a_four (E : ExactData a e P) : a ≠ 4 := by
  intro ha
  subst a
  exact E.not_seventeen_dvd_binary_source (by norm_num)

theorem exclude_a_five (E : ExactData a e P) : a ≠ 5 := by
  intro ha
  subst a
  have h11 : 11 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  exact E.source_not_successor h11 (by norm_num [Ordinary] : Ordinary 3)
    (by norm_num) (by norm_num)

theorem exclude_a_seven (E : ExactData a e P) : a ≠ 7 := by
  intro ha
  subst a
  have h43 : 43 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  have h11 : 11 ∈ P := E.successor_mem h43 (by norm_num [Ordinary]) (by norm_num)
  exact E.source_not_successor h11 (by norm_num [Ordinary] : Ordinary 3)
    (by norm_num) (by norm_num)

theorem exclude_a_eight (E : ExactData a e P) : a ≠ 8 := by
  intro ha
  subst a
  have h257 : 257 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  have h43 : 43 ∈ P := E.successor_mem h257 (by norm_num [Ordinary]) (by norm_num)
  have h11 : 11 ∈ P := E.successor_mem h43 (by norm_num [Ordinary]) (by norm_num)
  have heq := E.unique_parent h257 h11 (by norm_num [Ordinary] : Ordinary 3)
    (by norm_num) (by norm_num)
  norm_num at heq

theorem exclude_a_nine (E : ExactData a e P) : a ≠ 9 := by
  intro ha
  subst a
  exact E.ordinary_not_sq_source (by norm_num [Ordinary] : Ordinary 3) (by norm_num)

theorem not_six_eighty_three_dvd_binary_source (E : ExactData a e P) :
    ¬ 683 ∣ 2^a+1 := by
  intro hd
  have h683 : 683 ∈ P := E.source_mem (by norm_num [Ordinary]) hd
  exact E.ordinary_not_sq_successor h683 (by norm_num [Ordinary] : Ordinary 3)
    (by norm_num)

theorem exclude_a_eleven (E : ExactData a e P) : a ≠ 11 := by
  intro ha
  subst a
  exact E.not_six_eighty_three_dvd_binary_source (by norm_num)

theorem exclude_a_twelve (E : ExactData a e P) : a ≠ 12 := by
  intro ha
  subst a
  exact E.not_seventeen_dvd_binary_source (by norm_num)

theorem exclude_a_thirteen (E : ExactData a e P) : a ≠ 13 := by
  intro ha
  subst a
  have h2731 : 2731 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  have h683 : 683 ∈ P := E.successor_mem h2731 (by norm_num [Ordinary]) (by norm_num)
  exact E.ordinary_not_sq_successor h683 (by norm_num [Ordinary] : Ordinary 3)
    (by norm_num)

/-- The exact solutions in the stated exponent regime begin above the
entire checked finite prefix 0,...,13. -/
theorem fourteen_le_binary_exponent (E : ExactData a e P)
    (ha : 0 < a) (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) : 14 ≤ a := by
  obtain ⟨h1, h2, h6, h10⟩ := E.excludes_small_binary_exponents he h8
  have h3 := E.exclude_a_three
  have h4 := E.exclude_a_four
  have h5 := E.exclude_a_five
  have h7 := E.exclude_a_seven
  have h8a := E.exclude_a_eight
  have h9 := E.exclude_a_nine
  have h11 := E.exclude_a_eleven
  have h12 := E.exclude_a_twelve
  have h13 := E.exclude_a_thirteen
  omega

#print fourteen_le_binary_exponent
#print axioms fourteen_le_binary_exponent

end Erdos1052Phase3.ExactData

namespace Erdos1052Phase4.SmallBinaryLowerBound

open Erdos1052Phase3
open Erdos1052Phase3.UnitaryNormalization

theorem upstream_H2_fourteen_le_binary_exponent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5) (h8 : ¬ 8 ∣ n.factorization 5) :
    14 ≤ padicValNat 2 n := by
  have h := (exactData hn hr).fourteen_le_binary_exponent
    (factorization_two_pos hn hr) (by omega) h8
  simpa only [normalized_dyadic_exponent] using h

#print upstream_H2_fourteen_le_binary_exponent
#print axioms upstream_H2_fourteen_le_binary_exponent

end Erdos1052Phase4.SmallBinaryLowerBound
