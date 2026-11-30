/- SPDX-License-Identifier: Apache-2.0 -/
import SmoothGridTail
import ExactProductTail

/-!
# A uniform dyadic reciprocal tail for every actual exact-balance forest

No bound on the number of leaves or exceptional vertices occurs. The
smooth exponent pair of each actual leaf is computed from factorization.
-/

open scoped BigOperators

namespace Erdos1052Forest.NatForest

theorem reciprocal_tail_le_capped_leaf_sum (F : NatForest)
    {T : ℕ} (hT : 0 < T)
    (hlabel : ∀ p ∈ F.nodes, 1 < p)
    (hscale : ∀ p ∈ F.nodes, ∀ q ∈ F.children p, 2*(q-1) ≤ p-1) :
    (∑ p ∈ F.nodes.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2 * ∑ p ∈ F.leaves, min ((1:ℚ)/(T:ℚ)) ((1:ℚ)/((p:ℚ)-1)) := by
  classical
  let w : ℕ → ℚ := fun p => min ((1:ℚ)/(T:ℚ)) ((1:ℚ)/((p:ℚ)-1))
  have hTq : 0 < (T:ℚ) := by exact_mod_cast hT
  have hpp (p : ℕ) (hp : p ∈ F.leaves) : 0 < (p:ℚ)-1 := by
    have := hlabel p (F.leaves_subset_nodes hp)
    exact_mod_cast (show 0 < (p:ℤ)-1 by omega)
  have hsmall : (∑ p ∈ F.leaves.filter (fun p => p ≤ T), w p) =
      ((F.leaves.filter (fun p => p ≤ T)).card:ℚ)/(T:ℚ) := by
    have hs : ∀ p ∈ F.leaves.filter (fun p => p ≤ T), w p = (1:ℚ)/(T:ℚ) := by
      intro p hp
      obtain ⟨hpl, hpT⟩ := Finset.mem_filter.mp hp
      apply min_eq_left
      apply (div_le_div_iff₀ hTq (hpp p hpl)).mpr
      have hcast : (p:ℚ) ≤ (T:ℚ) := by exact_mod_cast hpT
      linarith
    rw [Finset.sum_congr rfl hs]
    simp [div_eq_mul_inv]
  have hlarge : (∑ p ∈ F.leaves.filter (fun p => T < p), w p) =
      ∑ p ∈ F.leaves.filter (fun p => T < p), (1:ℚ)/((p:ℚ)-1) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpl, hpT⟩ := Finset.mem_filter.mp hp
    apply min_eq_right
    apply (div_le_div_iff₀ (hpp p hpl) hTq).mpr
    have hcast : (T:ℚ) ≤ (p:ℚ)-1 := by
      exact_mod_cast (show (T:ℤ) ≤ (p:ℤ)-1 by omega)
    linarith
  have hsplit : (∑ p ∈ F.leaves.filter (fun p => p ≤ T), w p) +
      (∑ p ∈ F.leaves.filter (fun p => T < p), w p) = ∑ p ∈ F.leaves, w p := by
    simpa only [Nat.not_le] using
      (Finset.sum_filter_add_sum_filter_not F.leaves (fun p => p ≤ T) w)
  have htail := F.reciprocal_tail_le_small_and_large_leaves hT hlabel hscale
  rw [hsmall, hlarge] at hsplit
  rw [hsplit] at htail
  exact htail

end Erdos1052Forest.NatForest

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase8.SmoothGridTail
open Erdos1052Phase7.ExactAbundance

variable {a e : ℕ} {P : Finset ℕ}

def leafExponentPair (p : ℕ) : ℕ × ℕ :=
  ((p+1).factorization 2, (p+1).factorization 5)

theorem actual_leaf_smooth (E : ExactData a e P) {p : ℕ}
    (hp : p ∈ E.allForest.leaves) :
    p+1 = 2^(leafExponentPair p).1 * 5^(leafExponentPair p).2 := by
  obtain ⟨hpP, hc⟩ := Erdos1052Forest.NatForest.mem_leaves.mp hp
  have heq := ordinary_factorization_split (by omega : p+1 ≠ 0)
    (fun q hq => E.ordinary_not_sq_successor hpP hq)
  change ordinaryFactors (p+1) = ∅ at hc
  simpa [leafExponentPair, hc] using heq

theorem actual_leaf_pair_injective (E : ExactData a e P) :
    Set.InjOn leafExponentPair (E.allForest.leaves : Set ℕ) := by
  intro p hp q hq heq
  have hpq := E.actual_leaf_smooth hp
  have hqq := E.actual_leaf_smooth hq
  rw [heq] at hpq
  omega

theorem actual_leaf_capped_sum_le (E : ExactData a e P) (m : ℕ) :
    (∑ p ∈ E.allForest.leaves,
      min (1/(2:ℚ)^m) ((1:ℚ)/((p:ℚ)-1))) ≤
      (((m+1:ℕ):ℚ)^2+2)/(2:ℚ)^m := by
  classical
  let pairs := E.allForest.leaves.image leafExponentPair
  let w : ℕ × ℕ → ℚ := fun z =>
    min (1/(2:ℚ)^m) (2*(1/2:ℚ)^z.1*(1/5:ℚ)^z.2)
  have hh : ∀ z ∈ pairs, 1 ≤ z.1 := by
    intro z hz
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hz
    subst z
    have h := E.successor_factorization_two_pos (E.allForest.leaves_subset_nodes hp)
    exact h
  have hgrid := capped_smooth_grid pairs w m hh
    (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _)
  have hlocal : ∀ p ∈ E.allForest.leaves,
      min (1/(2:ℚ)^m) ((1:ℚ)/((p:ℚ)-1)) ≤ w (leafExponentPair p) := by
    intro p hp
    have hpP := E.allForest.leaves_subset_nodes hp
    have hp2 := (E.ordinary p hpP).1.two_le
    have hpne := (E.ordinary p hpP).2.1
    have hp3 : 3 ≤ p := by omega
    have hpq : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp3
    have hsrc : (p:ℚ)+1 = (2:ℚ)^(leafExponentPair p).1 * (5:ℚ)^(leafExponentPair p).2 := by
      exact_mod_cast E.actual_leaf_smooth hp
    have hgeom : 2*(1/2:ℚ)^(leafExponentPair p).1*(1/5:ℚ)^(leafExponentPair p).2 =
        2/((p:ℚ)+1) := by
      rw [hsrc]
      simp only [one_div_pow]
      ring
    have hpred : (1:ℚ)/((p:ℚ)-1) ≤ 2/((p:ℚ)+1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    dsimp [w]
    rw [hgeom]
    exact min_le_min le_rfl hpred
  calc
    _ ≤ ∑ p ∈ E.allForest.leaves, w (leafExponentPair p) := Finset.sum_le_sum hlocal
    _ = ∑ z ∈ pairs, w z := (Finset.sum_image E.actual_leaf_pair_injective).symm
    _ ≤ _ := hgrid

/-- A fully finite, uniform reciprocal tail for every actual solution.
Neither L nor K appears as a hypothesis or in the conclusion. -/
theorem reciprocal_tail_le_uniform_dyadic (E : ExactData a e P) (m : ℕ) :
    (∑ p ∈ P.filter (fun p => 2^m < p), (1:ℚ)/(p:ℚ)) ≤
      (2*((m+1:ℕ):ℚ)^2+4)/(2:ℚ)^m := by
  have htail := E.allForest.reciprocal_tail_le_capped_leaf_sum
    (T := 2^m) (by positivity)
    (fun p hp => (E.ordinary p hp).1.one_lt)
    (fun _ hp _ hq => E.child_doubling_scale hp hq)
  have hcap := E.actual_leaf_capped_sum_le m
  simp only [allForest_nodes, Nat.cast_pow, Nat.cast_ofNat] at htail
  calc
    _ ≤ 2*∑ p ∈ E.allForest.leaves, min (1/(2:ℚ)^m) ((1:ℚ)/((p:ℚ)-1)) := htail
    _ ≤ 2*((((m+1:ℕ):ℚ)^2+2)/(2:ℚ)^m) := mul_le_mul_of_nonneg_left hcap (by norm_num)
    _ = _ := by ring

theorem abundance_tail_le_uniform_dyadic (E : ExactData a e P) (m : ℕ) :
    ratio P - ratio (P.filter (fun p => p ≤ 2^m)) ≤
      (4*((m+1:ℕ):ℚ)^2+8)/(2:ℚ)^m := by
  have hdiff := E.ratio_difference_le_twice_reciprocal_tail
    (Finset.filter_subset (fun p => p ≤ 2^m) P)
  have heq : P \ P.filter (fun p => p ≤ 2^m) = P.filter (fun p => 2^m < p) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨hp, Nat.lt_of_not_ge (fun hle => hn ⟨hp, hle⟩)⟩
    · rintro ⟨hp, hgt⟩
      exact ⟨hp, fun h => (Nat.not_le.mpr hgt) h.2⟩
  rw [heq] at hdiff
  have htail := E.reciprocal_tail_le_uniform_dyadic m
  have hm := mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℚ) ≤ 2)
  have he : 2*((2*((m+1:ℕ):ℚ)^2+4)/(2:ℚ)^m) =
      (4*((m+1:ℕ):ℚ)^2+8)/(2:ℚ)^m := by ring
  rw [he] at hm
  exact hdiff.trans hm

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Forest.NatForest.reciprocal_tail_le_capped_leaf_sum
#print axioms Erdos1052Phase3.ExactData.actual_leaf_smooth
#print axioms Erdos1052Phase3.ExactData.actual_leaf_pair_injective
#print axioms Erdos1052Phase3.ExactData.actual_leaf_capped_sum_le
#print axioms Erdos1052Phase3.ExactData.reciprocal_tail_le_uniform_dyadic
#print axioms Erdos1052Phase3.ExactData.abundance_tail_le_uniform_dyadic
