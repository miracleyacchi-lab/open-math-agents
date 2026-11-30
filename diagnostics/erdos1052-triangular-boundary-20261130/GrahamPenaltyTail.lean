/- SPDX-License-Identifier: Apache-2.0 -/
import ActualSmoothTail
import BranchDefectAggregation

/-!
# The total defect of vertices with only large children is uniformly small

The local Graham factor is written as the all-child product times the
parent correction (p+1)/(p-1). For actual exact-balance forests this equals
the earlier smooth-multiplier expression. Consequently its linear defect
is at most the sum of the reciprocals of its children. Unique parenthood
then controls any collection of such vertices by one ordinary-prime tail.
-/

open scoped BigOperators

namespace Erdos1052Forest.NatForest

def grahamDefect (F : NatForest) (p : ℕ) : ℚ :=
  1 - (((p:ℚ)+1)/((p:ℚ)-1)) *
    ∏ q ∈ F.children p, (1-(1:ℚ)/(q:ℚ))

theorem grahamDefect_le_children_reciprocals (F : NatForest) {p : ℕ}
    (hp : 1 < p) (hq : ∀ q ∈ F.children p, 1 < q) :
    F.grahamDefect p ≤ ∑ q ∈ F.children p, (1:ℚ)/(q:ℚ) := by
  have hpq : 1 < (p:ℚ) := by exact_mod_cast hp
  have hfac0 : ∀ q ∈ F.children p, 0 ≤ 1-(1:ℚ)/(q:ℚ) := by
    intro q hqc
    have hqQ : 1 < (q:ℚ) := by exact_mod_cast hq q hqc
    have hi := (div_le_one (show 0 < (q:ℚ) by linarith)).mpr hqQ.le
    linarith
  have hfac1 : ∀ q ∈ F.children p, 1-(1:ℚ)/(q:ℚ) ≤ 1 := by
    intro q hqc
    have hqQ : 1 < (q:ℚ) := by exact_mod_cast hq q hqc
    have hi : 0 ≤ (1:ℚ)/(q:ℚ) := by positivity
    linarith
  have hprod : 0 ≤ ∏ q ∈ F.children p, (1-(1:ℚ)/(q:ℚ)) := Finset.prod_nonneg hfac0
  have hparent : 1 ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    apply (le_div_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr
    linarith
  have hsum := Erdos1052Phase7.BranchDefectAggregation.one_sub_prod_le_sum_one_sub
    (F.children p) (fun q => 1-(1:ℚ)/(q:ℚ)) hfac0 hfac1
  have hsimp : (∑ q ∈ F.children p, (1-(1-(1:ℚ)/(q:ℚ)))) =
      ∑ q ∈ F.children p, (1:ℚ)/(q:ℚ) := by
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsimp] at hsum
  dsimp [grahamDefect]
  nlinarith [mul_le_mul_of_nonneg_right hparent hprod]

theorem grahamDefect_sum_le_reciprocal_tail (F : NatForest)
    (J : Finset ℕ) (hJ : J ⊆ F.nodes) (T : ℕ)
    (hlabel : ∀ p ∈ F.nodes, 1 < p)
    (hlarge : ∀ p ∈ J, ∀ q ∈ F.children p, T < q) :
    (∑ p ∈ J, F.grahamDefect p) ≤
      ∑ q ∈ F.nodes.filter (fun q => T < q), (1:ℚ)/(q:ℚ) := by
  classical
  have hpair : (J : Set ℕ).PairwiseDisjoint F.children := by
    intro p hp r hr hne
    exact F.children_pairwise_disjoint (hJ hp) (hJ hr) hne
  have hsub : J.biUnion F.children ⊆ F.nodes.filter (fun q => T < q) := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_filter.mpr ⟨F.children_mem (hJ hp) hqp, hlarge p hp q hqp⟩
  calc
    _ ≤ ∑ p ∈ J, ∑ q ∈ F.children p, (1:ℚ)/(q:ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact F.grahamDefect_le_children_reciprocals (hlabel p (hJ hp))
        (fun q hq => hlabel q (F.children_mem (hJ hp) hq))
    _ = ∑ q ∈ J.biUnion F.children, (1:ℚ)/(q:ℚ) := (Finset.sum_biUnion hpair).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end Erdos1052Forest.NatForest

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

/-- The new parent/child notation is exactly the previous multiplier
definition on an actual support vertex, including its correct denominator. -/
theorem grahamDefect_eq_multiplier_defect (E : ExactData a e P) {p : ℕ}
    (hp : p ∈ P) :
    E.allForest.grahamDefect p =
      1 - (smoothMultiplier p:ℚ) *
        (∏ q ∈ E.allForest.children p, ((q:ℚ)-1)) / ((p:ℚ)-1) := by
  have hpQ : 1 < (p:ℚ) := by exact_mod_cast (E.ordinary p hp).1.one_lt
  have hqpos : ∀ q ∈ E.allForest.children p, (q:ℚ) ≠ 0 := by
    intro q hq
    have h := (E.ordinary q (E.allForest.children_mem hp hq)).1.pos
    exact_mod_cast Nat.ne_of_gt h
  have hprod : (∏ q ∈ E.allForest.children p, (q:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hqpos
  have hprec : (∏ q ∈ E.allForest.children p, (1-(1:ℚ)/(q:ℚ))) =
      (∏ q ∈ E.allForest.children p, ((q:ℚ)-1)) /
        (∏ q ∈ E.allForest.children p, (q:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    field_simp [hqpos q hq]
  have hnodeN := ordinary_factorization_split (by omega : p+1 ≠ 0)
    (fun q hq => E.ordinary_not_sq_successor hp hq)
  change p+1 = smoothMultiplier p * ∏ q ∈ E.allForest.children p, q at hnodeN
  have hnode : (p:ℚ)+1 = (smoothMultiplier p:ℚ) *
      ∏ q ∈ E.allForest.children p, (q:ℚ) := by
    have hc := congrArg (fun n : ℕ => (n:ℚ)) hnodeN
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_prod] using hc
  change 1 - (((p:ℚ)+1)/((p:ℚ)-1)) *
      (∏ q ∈ E.allForest.children p, (1-(1:ℚ)/(q:ℚ))) = _
  rw [hprec, hnode]
  have hden : (p:ℚ)-1 ≠ 0 := by linarith
  field_simp [hprod, hden]

/-- A collection of actual vertices, each of whose children exceeds the
cutoff, has uniformly small total linear Graham defect. In particular J
may be all branches with minimum child greater than 2^m. -/
theorem high_child_defect_sum_le_uniform_dyadic (E : ExactData a e P)
    (J : Finset ℕ) (hJ : J ⊆ P) (m : ℕ)
    (hlarge : ∀ p ∈ J, ∀ q ∈ E.allForest.children p, 2^m < q) :
    (∑ p ∈ J, E.allForest.grahamDefect p) ≤
      (2*((m+1:ℕ):ℚ)^2+4)/(2:ℚ)^m := by
  have hsum := E.allForest.grahamDefect_sum_le_reciprocal_tail J hJ (2^m)
    (fun p hp => (E.ordinary p hp).1.one_lt) hlarge
  exact hsum.trans (E.reciprocal_tail_le_uniform_dyadic m)

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Forest.NatForest.grahamDefect_le_children_reciprocals
#print axioms Erdos1052Forest.NatForest.grahamDefect_sum_le_reciprocal_tail
#print axioms Erdos1052Phase3.ExactData.grahamDefect_eq_multiplier_defect
#print axioms Erdos1052Phase3.ExactData.high_child_defect_sum_le_uniform_dyadic
