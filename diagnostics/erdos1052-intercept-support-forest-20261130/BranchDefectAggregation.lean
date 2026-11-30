/- SPDX-License-Identifier: Apache-2.0 -/
import MultiChildGraham
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Additive branch defects retain all unselected-child charges

This file separates three quantities: the sum of local linear defects,
the defect of their product, and the logarithmic loss. The first is at
least the second. Thus a product charge on all extra children implies a
nonlinear lower bound on the sum of branch defects, without a degree cap.
-/

namespace Erdos1052Phase7.BranchDefectAggregation

open scoped BigOperators

theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h0 : 0 ≤ f i := hf0 i (by simp)
    have h1 : f i ≤ 1 := hf1 i (by simp)
    have hs0 : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf0 j (by simp [hj])
    have hs1 : ∀ j ∈ s, f j ≤ 1 := fun j hj => hf1 j (by simp [hj])
    have hp0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg hs0
    have hp1 : (∏ j ∈ s, f j) ≤ 1 := Finset.prod_le_one hs0 hs1
    have hh := ih hs0 hs1
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hp1)]

/-- The grouped products may have arbitrarily many factors per group. -/
theorem grouped_strict_defect_bound {ι : Type*} (s : Finset ι)
    (rho charge : ι → ℚ) (hs : s.Nonempty)
    (hc0 : ∀ i ∈ s, 0 ≤ charge i) (hc1 : ∀ i ∈ s, charge i ≤ 1)
    (hr : ∀ i ∈ s, rho i < charge i) :
    1 - ∏ i ∈ s, charge i < ∑ i ∈ s, (1 - rho i) := by
  apply lt_of_le_of_lt (one_sub_prod_le_sum_one_sub s charge hc0 hc1)
  exact Finset.sum_lt_sum_of_nonempty hs (fun i hi => by linarith [hr i hi])

/-- Discarding factors in [0,1] only increases a finite product. -/
theorem prod_le_prod_subset {ι : Type*} (s t : Finset ι) (h : t ⊆ s)
    (f : ι → ℚ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  exact Finset.prod_le_prod_of_subset_of_le_one h h0 (fun i hi _ => h1 i hi)

/-- A cutoff count controls a product charge, independently of degrees. -/
theorem cutoff_product_bound (s : Finset ℕ) {B : ℚ} (hB : 1 < B)
    (hq : ∀ q ∈ s, 1 < (q : ℚ)) :
    (∏ q ∈ s, (1 - 1 / (q : ℚ))) ≤
      (1 - 1 / B) ^ (s.filter (fun q : ℕ => (q : ℚ) ≤ B)).card := by
  classical
  let t := s.filter (fun q : ℕ => (q : ℚ) ≤ B)
  have hf0 : ∀ q ∈ s, 0 ≤ 1 - 1 / (q : ℚ) := by
    intro q hq'
    have hqpos : 0 < (q : ℚ) := by linarith [hq q hq']
    have hinv : 1 / (q : ℚ) ≤ 1 := (div_le_one hqpos).mpr (by linarith [hq q hq'])
    linarith
  have hf1 : ∀ q ∈ s, 1 - 1 / (q : ℚ) ≤ 1 := by
    intro q hq'
    have hqpos : 0 < (q : ℚ) := by linarith [hq q hq']
    have hinv : 0 ≤ 1 / (q : ℚ) := by positivity
    linarith
  calc
    (∏ q ∈ s, (1 - 1 / (q : ℚ))) ≤ ∏ q ∈ t, (1 - 1 / (q : ℚ)) :=
      prod_le_prod_subset s t (Finset.filter_subset _ _) _ hf0 hf1
    _ ≤ ∏ _q ∈ t, (1 - 1 / B) := by
      apply Finset.prod_le_prod
      · intro q hq'
        exact hf0 q (Finset.mem_filter.mp hq').1
      · intro q hq'
        obtain ⟨hqs, hqB⟩ := Finset.mem_filter.mp hq'
        have hqpos : 0 < (q : ℚ) := by linarith [hq q hqs]
        have hBpos : 0 < B := by linarith
        have hinv : 1 / B ≤ 1 / (q : ℚ) :=
          (div_le_div_iff₀ hBpos hqpos).mpr (by simpa using hqB)
        linarith
    _ = (1 - 1 / B) ^ (s.filter (fun q : ℕ => (q : ℚ) ≤ B)).card := by
      simp [t]

/-- An entirely rational weaker bound, convenient for arithmetic checking. -/
theorem cutoff_power_defect_lower {B : ℚ} (hB : 1 < B) (n : ℕ) :
    (n : ℚ) / (B + n) ≤ 1 - (1 - 1 / B) ^ n := by
  have hBpos : 0 < B := by linarith
  have hx0 : 0 ≤ 1 - 1 / B := by
    have h := (div_le_one hBpos).mpr (show (1 : ℚ) ≤ B by linarith)
    linarith
  have main : ∀ n : ℕ, (1 - 1 / B) ^ n * (B + n) ≤ B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n : ℚ) := by positivity
      have hpow : 0 ≤ (1 - 1 / B) ^ n := pow_nonneg hx0 n
      have hBne : B ≠ 0 := ne_of_gt hBpos
      have hidentity : (1 - 1 / B) * (B + (n + 1 : ℕ)) =
          B + n - (n + 1 : ℕ) / B := by
        push_cast
        field_simp
        ring
      rw [pow_succ]
      rw [mul_assoc, hidentity]
      have hdiv : 0 ≤ (n + 1 : ℕ) / B := by positivity
      nlinarith [mul_nonneg hpow hdiv]
  have hn : 0 ≤ (n : ℚ) := by positivity
  have hd : 0 < B + n := by linarith
  apply (div_le_iff₀ hd).mpr
  nlinarith [main n]

/-- Finite families of disjoint child-charge sets retain every charge.
The nonempty index set is the set of branches; empty branches are handled
separately by the non-strict trivial bound. -/
theorem all_extra_children_defect_bound {ι : Type*} [DecidableEq ι]
    (branches : Finset ι) (children : ι → Finset ℕ) (rho : ι → ℚ)
    (hne : branches.Nonempty)
    (hdisjoint : (branches : Set ι).PairwiseDisjoint children)
    (hchild : ∀ p ∈ branches, ∀ q ∈ children p, 1 < (q : ℚ))
    (hrho : ∀ p ∈ branches, rho p < ∏ q ∈ children p, (1 - 1 / (q : ℚ))) :
    1 - ∏ q ∈ branches.biUnion children, (1 - 1 / (q : ℚ)) <
      ∑ p ∈ branches, (1 - rho p) := by
  classical
  have hc0 : ∀ p ∈ branches, 0 ≤ ∏ q ∈ children p, (1 - 1 / (q : ℚ)) := by
    intro p hp
    apply Finset.prod_nonneg
    intro q hq
    have hpos : 0 < (q : ℚ) := by linarith [hchild p hp q hq]
    have h := (div_le_one hpos).mpr (show (1 : ℚ) ≤ q by linarith [hchild p hp q hq])
    linarith
  have hc1 : ∀ p ∈ branches, (∏ q ∈ children p, (1 - 1 / (q : ℚ))) ≤ 1 := by
    intro p hp
    apply Finset.prod_le_one
    · intro q hq
      have hpos : 0 < (q : ℚ) := by linarith [hchild p hp q hq]
      have h := (div_le_one hpos).mpr (show (1 : ℚ) ≤ q by linarith [hchild p hp q hq])
      linarith
    · intro q hq
      have hpos : 0 < (q : ℚ) := by linarith [hchild p hp q hq]
      have h : 0 ≤ 1 / (q : ℚ) := by positivity
      linarith
  have h := grouped_strict_defect_bound branches rho
    (fun p => ∏ q ∈ children p, (1 - 1 / (q : ℚ))) hne hc0 hc1 hrho
  rw [Finset.prod_biUnion hdisjoint]
  exact h

/-- Direct lower bound for the sum of branch defects using only the
number of charged children at or below a cutoff; no degree cap occurs. -/
theorem cutoff_branch_defect_bound {ι : Type*} [DecidableEq ι]
    (branches : Finset ι) (children : ι → Finset ℕ) (rho : ι → ℚ)
    (hne : branches.Nonempty)
    (hdisjoint : (branches : Set ι).PairwiseDisjoint children)
    (hchild : ∀ p ∈ branches, ∀ q ∈ children p, 1 < (q : ℚ))
    (hrho : ∀ p ∈ branches, rho p < ∏ q ∈ children p, (1 - 1 / (q : ℚ)))
    {B : ℚ} (hB : 1 < B) :
    1 - (1 - 1 / B) ^
        ((branches.biUnion children).filter (fun q : ℕ => (q : ℚ) ≤ B)).card <
      ∑ p ∈ branches, (1 - rho p) := by
  have hq : ∀ q ∈ branches.biUnion children, 1 < (q : ℚ) := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := Finset.mem_biUnion.mp hq
    exact hchild p hp q hpq
  have hbound := cutoff_product_bound (branches.biUnion children) hB hq
  have hstrict := all_extra_children_defect_bound branches children rho
    hne hdisjoint hchild hrho
  linarith

theorem rational_cutoff_branch_defect_bound {ι : Type*} [DecidableEq ι]
    (branches : Finset ι) (children : ι → Finset ℕ) (rho : ι → ℚ)
    (hne : branches.Nonempty)
    (hdisjoint : (branches : Set ι).PairwiseDisjoint children)
    (hchild : ∀ p ∈ branches, ∀ q ∈ children p, 1 < (q : ℚ))
    (hrho : ∀ p ∈ branches, rho p < ∏ q ∈ children p, (1 - 1 / (q : ℚ)))
    {B : ℚ} (hB : 1 < B) :
    let n := ((branches.biUnion children).filter (fun q : ℕ => (q : ℚ) ≤ B)).card
    (n : ℚ) / (B + n) < ∑ p ∈ branches, (1 - rho p) := by
  dsimp only
  exact lt_of_le_of_lt (cutoff_power_defect_lower hB _)
    (cutoff_branch_defect_bound branches children rho hne hdisjoint hchild hrho hB)

#print axioms one_sub_prod_le_sum_one_sub
#print axioms grouped_strict_defect_bound
#print axioms prod_le_prod_subset
#print axioms cutoff_product_bound
#print axioms cutoff_power_defect_lower
#print axioms all_extra_children_defect_bound
#print axioms cutoff_branch_defect_bound
#print axioms rational_cutoff_branch_defect_bound

end Erdos1052Phase7.BranchDefectAggregation
