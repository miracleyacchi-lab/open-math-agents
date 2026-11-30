/- SPDX-License-Identifier: Apache-2.0 -/
import FiniteCutoffNumerics
import ExactProductTail
import ForestReciprocalTail

/-!
# An explicit bound from actual bounded forest complexity

The complete theorem is derived from ExactData and actual leaf/exception
counts. All graph, reciprocal-tail, rational-gap, source-error, and
finite-counting obligations are discharged by checked earlier lemmas.
The structural bounds remain hypotheses; no unconditional H2 bound is
claimed.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance
open Erdos1052Phase7.FiniteThreshold

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

/-- A large source exponent forces a genuine critical vertex in the
prescribed interval of the complete actual prime forest. -/
theorem critical_interval_of_large_exponent (E : ExactData a e P)
    {L0 H : ℕ} (hL : E.Ltotal ≤ L0) (hH : 2 ≤ H)
    (hx : 2*(chainCap H)^2+5 ≤ max a e) :
    ∃ q ∈ E.criticalVertices, H < q ∧ q ≤ nextCutoff L0 H := by
  classical
  by_contra hnone
  have hempty : ∀ q ∈ E.criticalVertices, H < q → nextCutoff L0 H < q := by
    intro q hq hqH
    by_contra hnq
    exact hnone ⟨q, hq, hqH, Nat.le_of_not_gt hnq⟩
  let S := P.filter (fun p => p ≤ nextCutoff L0 H)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hC : 1 ≤ chainCap H := by have := self_le_chainCap H; omega
  have hcut : ∀ p ∈ S, p ≤ chainCap H := by
    intro p hp
    obtain ⟨hpP, hpU⟩ := Finset.mem_filter.mp hp
    exact E.empty_critical_interval_bounds_nodes hempty hpP hpU
  have hU : 0 < nextCutoff L0 H := by
    have := nextCutoff_gt_chainCap L0 hH
    omega
  have hdiff : P \ S = P.filter (fun p => nextCutoff L0 H < p) := by
    ext p
    by_cases hp : p ∈ P <;> simp [S, hp, not_le]
  have htail : (∑ p ∈ P \ S, (1:ℚ)/(p:ℚ)) ≤
      2*(L0:ℚ)/(nextCutoff L0 H:ℚ) := by
    rw [hdiff]
    exact E.reciprocal_tail_le_of_leaves_le hU hL
  have hproduct := E.ratio_difference_le_cutoff hSP htail
  by_cases ha : 2*(chainCap H)^2+5 ≤ a
  · have hgap := E.bounded_subset_uniform_five_gap hSP hC hcut
    have hupper := E.five_target_gap_le_tail_plus_source hproduct
    exact no_large_gap_with_small_tail hH ha hgap hupper
  · have he : 2*(chainCap H)^2+5 ≤ e := by omega
    have hgap := E.bounded_subset_uniform_two_gap hSP hC hcut
    have hupper := E.two_target_gap_le_tail_plus_source hproduct
    exact no_large_gap_with_small_tail hH he hgap hupper

/-- Fully checked explicit two-exponent bound. In particular, no interval
forcing or product-tail conclusion is supplied as an assumption. -/
theorem explicit_max_bound (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    max a e ≤ exponentCap L0 K0 := by
  have hc := E.criticalVertices_card_le
  have hcard : E.criticalVertices.card ≤ 2*L0+K0 := by omega
  apply exponent_le_cap_of_cutoff_forcing hcard
  intro H hH hx
  exact E.critical_interval_of_large_exponent hL hH hx

/-- The original positive-exponent formulation, retained verbatim in
scope although the preceding theorem proves a stronger domain. -/
theorem positive_explicit_max_bound (E : ExactData a e P)
    (_ha : 1 ≤ a) (_he : 1 ≤ e) {L0 K0 : ℕ}
    (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    max a e ≤ exponentCap L0 K0 := E.explicit_max_bound hL hK

theorem explicit_bound_a (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    a ≤ exponentCap L0 K0 := le_trans (le_max_left a e) (E.explicit_max_bound hL hK)

theorem explicit_bound_e (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    e ≤ exponentCap L0 K0 := le_trans (le_max_right a e) (E.explicit_max_bound hL hK)

/-- Precise effective escape alternative; it is not an exclusion of escape. -/
theorem complexity_escape_of_large_exponent (E : ExactData a e P)
    {L0 K0 : ℕ} (hx : exponentCap L0 K0 < max a e) :
    L0 < E.Ltotal ∨ K0 < E.Ktotal := by
  by_contra h
  have hL : E.Ltotal ≤ L0 := by omega
  have hK : E.Ktotal ≤ K0 := by omega
  have := E.explicit_max_bound hL hK
  omega

#print axioms critical_interval_of_large_exponent
#print axioms explicit_max_bound
#print axioms positive_explicit_max_bound
#print axioms explicit_bound_a
#print axioms explicit_bound_e
#print axioms complexity_escape_of_large_exponent

end Erdos1052Phase3.ExactData
