/- SPDX-License-Identifier: Apache-2.0 -/
import UniformTailExclusion
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Exact cancellation at the roots of a finite prefix

Every complete child set inside a decreasing forest cancels once, by
unique parenthood. For an actual prime prefix, the only uncancelled
ordinary factors are its roots; its numerator is a power of 2 times a
power of 5 and is coprime to this root product.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance

namespace Erdos1052Forest.NatForest

/-- Finite cancellation; no limiting operation and no valuation premise. -/
theorem root_product_cancellation (F : NatForest) (M : ℕ → ℕ)
    (hfactor : ∀ p ∈ F.nodes, p+1 = M p * ∏ q ∈ F.children p, q) :
    numerator F.nodes * denominator F.roots =
      (∏ p ∈ F.nodes, M p) * denominator F.nodes := by
  classical
  have hprod : (∏ p ∈ F.nodes, (p+1)) =
      (∏ p ∈ F.nodes, M p) * (∏ p ∈ F.nodes, ∏ q ∈ F.children p, q) := by
    calc
      _ = ∏ p ∈ F.nodes, (M p * ∏ q ∈ F.children p, q) :=
        Finset.prod_congr rfl hfactor
      _ = _ := Finset.prod_mul_distrib
  have hchildren : (∏ p ∈ F.nodes, ∏ q ∈ F.children p, q) =
      ∏ q ∈ F.nodes \ F.roots, q := by
    rw [← Finset.prod_biUnion F.children_pairwise_disjoint, F.biUnion_children]
  unfold numerator denominator
  rw [hprod, hchildren, mul_assoc, Finset.prod_sdiff F.roots_subset_nodes]

end Erdos1052Forest.NatForest

namespace Erdos1052Phase9.PrefixRootProduct

def smoothNumerator (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, Erdos1052Phase3.ExactData.smoothMultiplier p

theorem smoothNumerator_eq_powers (S : Finset ℕ) :
    smoothNumerator S =
      2^(∑ p ∈ S, (p+1).factorization 2) *
      5^(∑ p ∈ S, (p+1).factorization 5) := by
  simp only [smoothNumerator, Erdos1052Phase3.ExactData.smoothMultiplier,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Erdos1052Phase9.PrefixRootProduct

namespace Erdos1052Phase3.ExactData

open Erdos1052Forest
open Erdos1052Phase9.PrefixRootProduct

variable {a e : ℕ} {P : Finset ℕ}

noncomputable def prefixRoots (E : ExactData a e P) (T : ℕ) : Finset ℕ :=
  (E.allForest.lowerForest T).roots

noncomputable def prefixRootProduct (E : ExactData a e P) (T : ℕ) : ℕ :=
  denominator (E.prefixRoots T)

theorem prefixRoots_subset_prefix (E : ExactData a e P) (T : ℕ) :
    E.prefixRoots T ⊆ P.filter (fun p => p ≤ T) :=
  (E.allForest.lowerForest T).roots_subset_nodes

theorem prefixRootProduct_pos (E : ExactData a e P) (T : ℕ) :
    0 < E.prefixRootProduct T :=
  E.denominator_pos ((E.prefixRoots_subset_prefix T).trans (Finset.filter_subset _ _))

theorem prefix_root_cancellation (E : ExactData a e P) (T : ℕ) :
    numerator (P.filter (fun p => p ≤ T)) * E.prefixRootProduct T =
      smoothNumerator (P.filter (fun p => p ≤ T)) *
        denominator (P.filter (fun p => p ≤ T)) := by
  apply (E.allForest.lowerForest T).root_product_cancellation smoothMultiplier
  intro p hp
  have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
  exact ordinary_factorization_split (by omega : p+1 ≠ 0)
    (fun q hq => E.ordinary_not_sq_successor hpP hq)

/-- The denominator contains only the prefix roots, not all prefix vertices. -/
theorem prefix_ratio_eq_root_quotient (E : ExactData a e P) (T : ℕ) :
    ratio (P.filter (fun p => p ≤ T)) =
      (smoothNumerator (P.filter (fun p => p ≤ T)):ℚ) /
        (E.prefixRootProduct T:ℚ) := by
  have hd : (denominator (P.filter (fun p => p ≤ T)):ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (E.denominator_pos (Finset.filter_subset _ _))
  have hr : (E.prefixRootProduct T:ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (E.prefixRootProduct_pos T)
  unfold ratio
  apply (div_eq_div_iff hd hr).mpr
  exact_mod_cast E.prefix_root_cancellation T

theorem prefixRootProduct_dvd_prefix_denominator (E : ExactData a e P) (T : ℕ) :
    E.prefixRootProduct T ∣ denominator (P.filter (fun p => p ≤ T)) := by
  unfold prefixRootProduct denominator
  refine ⟨∏ q ∈ (P.filter (fun p => p ≤ T)) \ E.prefixRoots T, q, ?_⟩
  simpa only [mul_comm] using
    (Finset.prod_sdiff (f := fun q : ℕ => q) (E.prefixRoots_subset_prefix T)).symm

theorem prefix_smooth_coprime_root_product (E : ExactData a e P) (T : ℕ) :
    (smoothNumerator (P.filter (fun p => p ≤ T))).Coprime (E.prefixRootProduct T) := by
  rw [smoothNumerator_eq_powers]
  have htwo : (2:ℕ).Coprime (E.prefixRootProduct T) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqo := E.ordinary q (Finset.mem_filter.mp ((E.prefixRoots_subset_prefix T) hq)).1
    exact (Nat.coprime_primes Nat.prime_two hqo.1).mpr (Ne.symm hqo.2.1)
  have hfive : (5:ℕ).Coprime (E.prefixRootProduct T) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqo := E.ordinary q (Finset.mem_filter.mp ((E.prefixRoots_subset_prefix T) hq)).1
    exact (Nat.coprime_primes (by norm_num : Nat.Prime 5) hqo.1).mpr (Ne.symm hqo.2.2)
  exact (htwo.pow_left _).mul_left (hfive.pow_left _)

#print axioms prefix_root_cancellation
#print axioms prefix_ratio_eq_root_quotient
#print axioms prefixRootProduct_dvd_prefix_denominator
#print axioms prefix_smooth_coprime_root_product

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Forest.NatForest.root_product_cancellation
#print axioms Erdos1052Phase9.PrefixRootProduct.smoothNumerator_eq_powers
