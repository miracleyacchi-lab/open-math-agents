/- SPDX-License-Identifier: Apache-2.0 -/
import ExactPrefixRootProduct

/-!
# Source roots, unfilled boundary roots, and exact prefix completion

A root of the lower prefix is either a true source root or a child of
a vertex above the cutoff. The exact completion equation retains both
complete sources and the reduced root denominator.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance
open Erdos1052Phase9.PrefixRootProduct

namespace Erdos1052Forest.NatForest

noncomputable def lowerBoundaryRoots (F : NatForest) (T : ℕ) : Finset ℕ :=
  (F.lowerForest T).roots \ F.roots

theorem small_roots_subset_lower_roots (F : NatForest) (T : ℕ) :
    F.roots.filter (fun q => q ≤ T) ⊆ (F.lowerForest T).roots := by
  intro q hq
  obtain ⟨hqroot, hqT⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqF, hqparents⟩ := mem_roots.mp hqroot
  apply mem_roots.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hqF, hqT⟩,
    fun p hp => hqparents p (Finset.mem_filter.mp hp).1⟩

/-- Boundary roots are precisely the children crossing the cutoff. -/
theorem mem_lowerBoundaryRoots_iff (F : NatForest) (T q : ℕ) :
    q ∈ F.lowerBoundaryRoots T ↔ q ∈ F.nodes ∧ q ≤ T ∧
      ∃ p ∈ F.nodes, T < p ∧ q ∈ F.children p := by
  classical
  constructor
  · intro hq
    obtain ⟨hqprefix, hqnot⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqnode, hqparents⟩ := mem_roots.mp hqprefix
    obtain ⟨hqF, hqT⟩ := Finset.mem_filter.mp hqnode
    have hparent : ∃ p ∈ F.nodes, q ∈ F.children p := by
      by_contra! h
      exact hqnot (mem_roots.mpr ⟨hqF, h⟩)
    obtain ⟨p, hp, hqp⟩ := hparent
    refine ⟨hqF, hqT, p, hp, ?_, hqp⟩
    by_contra! hpT
    exact hqparents p (Finset.mem_filter.mpr ⟨hp, hpT⟩) hqp
  · rintro ⟨hqF, hqT, p, hp, hpT, hqp⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_roots.mpr ⟨Finset.mem_filter.mpr ⟨hqF, hqT⟩, ?_⟩, ?_⟩
    · intro r hr hqr
      obtain ⟨hrF, hrT⟩ := Finset.mem_filter.mp hr
      have heq := F.unique_parent hp hrF hqp hqr
      omega
    · intro hqroot
      exact (mem_roots.mp hqroot).2 p hp hqp

theorem lower_roots_partition (F : NatForest) (T : ℕ) :
    (F.lowerForest T).roots =
      F.roots.filter (fun q => q ≤ T) ∪ F.lowerBoundaryRoots T := by
  classical
  ext q
  constructor
  · intro hq
    by_cases hqF : q ∈ F.roots
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hqF,
        (Finset.mem_filter.mp ((F.lowerForest T).roots_subset_nodes hq)).2⟩
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, hqF⟩)
  · intro hq
    rcases Finset.mem_union.mp hq with hsource | hboundary
    · exact F.small_roots_subset_lower_roots T hsource
    · exact (Finset.mem_sdiff.mp hboundary).1

theorem lower_root_product_partition (F : NatForest) (T : ℕ) :
    denominator (F.lowerForest T).roots =
      denominator (F.roots.filter (fun q => q ≤ T)) *
        denominator (F.lowerBoundaryRoots T) := by
  have hdis : Disjoint (F.roots.filter (fun q => q ≤ T)) (F.lowerBoundaryRoots T) := by
    apply Finset.disjoint_left.mpr
    intro q hq1 hq2
    exact (Finset.mem_sdiff.mp hq2).2 (Finset.mem_filter.mp hq1).1
  unfold denominator
  rw [F.lower_roots_partition T, Finset.prod_union hdis]

end Erdos1052Forest.NatForest

namespace Erdos1052Phase3.ExactData

open Erdos1052Forest

variable {a e : ℕ} {P : Finset ℕ}

theorem allForest_roots_eq_source_factors (E : ExactData a e P) :
    E.allForest.roots = ordinaryFactors (2^a+1) ∪ ordinaryFactors (5^e+1) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hqP, hparents⟩ := NatForest.mem_roots.mp hq
    have hqo := E.ordinary q hqP
    rcases E.source_or_parent hqP with h2 | h5 | ⟨p, hp, hqp⟩
    · exact Finset.mem_union_left _
        (mem_ordinaryFactors.mpr ⟨hqo, h2, Nat.succ_ne_zero _⟩)
    · exact Finset.mem_union_right _
        (mem_ordinaryFactors.mpr ⟨hqo, h5, Nat.succ_ne_zero _⟩)
    · exact False.elim (hparents p hp
        (mem_ordinaryFactors.mpr ⟨hqo, hqp, Nat.succ_ne_zero _⟩))
  · intro hq
    rcases Finset.mem_union.mp hq with hq2 | hq5
    · obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq2
      apply NatForest.mem_roots.mpr
      exact ⟨E.source_mem hqo hqd,
        fun p hp hqp => E.source_not_successor hp hqo hqd
          (mem_ordinaryFactors.mp hqp).2.1⟩
    · obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq5
      apply NatForest.mem_roots.mpr
      exact ⟨E.five_source_mem hqo hqd,
        fun p hp hqp => E.five_source_not_successor hp hqo hqd
          (mem_ordinaryFactors.mp hqp).2.1⟩

/-- The reduced prefix denominator is the product of already visible
source roots and the ordinary roots that must receive a higher parent. -/
theorem prefix_root_product_source_boundary (E : ExactData a e P) (T : ℕ) :
    E.prefixRootProduct T =
      denominator ((ordinaryFactors (2^a+1) ∪ ordinaryFactors (5^e+1)).filter
        (fun q => q ≤ T)) * denominator (E.allForest.lowerBoundaryRoots T) := by
  have h := E.allForest.lower_root_product_partition T
  rw [E.allForest_roots_eq_source_factors] at h
  exact h

/-- Exact finite completion, with no suppressed ordinary factors or
assumption that all remaining vertices form one chain. -/
theorem prefix_completion_equation (E : ExactData a e P) (T : ℕ) :
    (2^a+1)*(5^e+1) * smoothNumerator (P.filter (fun p => p ≤ T)) *
        numerator (P \ P.filter (fun p => p ≤ T)) =
      2^(a+1)*5^e * E.prefixRootProduct T *
        denominator (P \ P.filter (fun p => p ≤ T)) := by
  let S := P.filter (fun p => p ≤ T)
  have hs : S ⊆ P := Finset.filter_subset _ _
  have hn : numerator (P \ S) * numerator S = numerator P :=
    Finset.prod_sdiff hs
  have hd : denominator (P \ S) * denominator S = denominator P :=
    Finset.prod_sdiff hs
  have hc := E.prefix_root_cancellation T
  have hb : (2^a+1)*(5^e+1)*numerator P = 2^(a+1)*5^e*denominator P := E.balance
  apply mul_right_cancel₀ (Nat.ne_of_gt (E.denominator_pos hs))
  change ((2^a+1)*(5^e+1)*smoothNumerator S*numerator (P \ S))*denominator S =
    (2^(a+1)*5^e*E.prefixRootProduct T*denominator (P \ S))*denominator S
  calc
    _ = (2^a+1)*(5^e+1)*(smoothNumerator S*denominator S)*numerator (P \ S) := by ring
    _ = (2^a+1)*(5^e+1)*(numerator S*E.prefixRootProduct T)*numerator (P \ S) := by rw [← hc]
    _ = ((2^a+1)*(5^e+1)*numerator P)*E.prefixRootProduct T := by rw [← hn]; ring
    _ = (2^(a+1)*5^e*denominator P)*E.prefixRootProduct T := by rw [hb]
    _ = _ := by rw [← hd]; ring

#print axioms allForest_roots_eq_source_factors
#print axioms prefix_root_product_source_boundary
#print axioms prefix_completion_equation

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Forest.NatForest.mem_lowerBoundaryRoots_iff
#print axioms Erdos1052Forest.NatForest.lower_roots_partition
#print axioms Erdos1052Forest.NatForest.lower_root_product_partition
