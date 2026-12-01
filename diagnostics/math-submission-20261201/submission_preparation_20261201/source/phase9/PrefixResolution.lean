/- SPDX-License-Identifier: Apache-2.0 -/
import PrefixRootCertificates
import ExactPrefixCompletion
import SmoothTailModulus

/-!
# A finite resolution bound for a fixed prefix

The source identities and uniform tail rule out postponing every new
vertex past an explicit root-product-dependent cutoff. The first new
vertex can only consume roots on the old cutoff boundary.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance
open Erdos1052Phase8.SmoothGridTail

namespace Erdos1052Phase9.PrefixResolution

def resolutionExponent (D : ℕ) : ℕ := 2*(D^2+4)+8
def resolutionCutoff (D : ℕ) : ℕ := 2^(resolutionExponent D)

theorem modulus_below_root_gap {D : ℕ} (hD : 0 < D) :
    (3:ℚ)/(2:ℚ)^(D^2+4) < 1/(4*(D:ℚ)^2) := by
  have hpN : 12*D^2 < 2^(D^2+4) := by
    have hh : D^2 < 2^(D^2) := Nat.lt_two_pow_self
    rw [pow_add]
    norm_num
    omega
  have hpQ : (12:ℚ)*(D:ℚ)^2 < (2:ℚ)^(D^2+4) := by exact_mod_cast hpN
  have hdQ : (0:ℚ) < D := by exact_mod_cast hD
  apply (div_lt_div_iff₀ (by positivity : (0:ℚ) < (2:ℚ)^(D^2+4))
    (by positivity : (0:ℚ) < 4*(D:ℚ)^2)).mpr
  nlinarith

theorem source_error_le_modulus {n x : ℕ} (hx : n+1 ≤ x) :
    (2:ℚ)/(2:ℚ)^x ≤ 1/(2:ℚ)^n := by
  have hpow : (2:ℚ)^(n+1) ≤ (2:ℚ)^x := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hx
  apply (div_le_div_iff₀ (by positivity : (0:ℚ) < (2:ℚ)^x)
    (by positivity : (0:ℚ) < (2:ℚ)^n)).mpr
  rw [pow_succ] at hpow
  nlinarith

end Erdos1052Phase9.PrefixResolution

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase9.PrefixResolution

variable {a e : ℕ} {P : Finset ℕ}

theorem ratio_mono_on_subsets (E : ExactData a e P)
    {S T : Finset ℕ} (hST : S ⊆ T) (hTP : T ⊆ P) : ratio S ≤ ratio T := by
  rw [ratio_eq_prod, ratio_eq_prod]
  apply Finset.prod_le_prod_of_subset_of_one_le hST
  · intro p hp
    have hpos : (0:ℚ) < p := by exact_mod_cast (E.ordinary p (hTP (hST hp))).1.pos
    exact (div_pos (by linarith) hpos).le
  · intro p hp _
    have hpos : (0:ℚ) < p := by exact_mod_cast (E.ordinary p (hTP hp)).1.pos
    apply (le_div_iff₀ hpos).mpr
    linarith

theorem abundance_tail_explicit_modulus (E : ExactData a e P) (n : ℕ) :
    ratio P-ratio (P.filter (fun p => p ≤ 2^(2*n+8))) ≤ 2/(2:ℚ)^n := by
  have htail := E.abundance_tail_le_uniform_dyadic (2*n+8)
  have hmod := tail_bound_at_modulus n
  have hid : (4*((2*n+8+1:ℕ):ℚ)^2+8)/(2:ℚ)^(2*n+8) =
      2*((2*((2*n+8+1:ℕ):ℚ)^2+4)/(2:ℚ)^(2*n+8)) := by ring
  rw [hid] at htail
  rw [show (2:ℚ)/(2:ℚ)^n = 2*(1/(2:ℚ)^n) by ring]
  linarith

/-- A source-exponent bound when the resolution prefix is contained in
the given prefix. No ordering of the two cutoffs is assumed. -/
theorem source_exponents_lt_resolution_of_prefix_contained
    (E : ExactData a e P) (H : ℕ)
    (hcontained : P.filter (fun p => p ≤ resolutionCutoff (E.prefixRootProduct H)) ⊆
      P.filter (fun p => p ≤ H)) :
    max a e < resolutionExponent (E.prefixRootProduct H) := by
  let D := E.prefixRootProduct H
  let n := D^2+4
  have htail : ratio P-ratio (P.filter (fun p => p ≤ H)) ≤ 2/(2:ℚ)^n := by
    have ht := E.abundance_tail_explicit_modulus n
    change ratio P-ratio (P.filter (fun p => p ≤ resolutionCutoff D)) ≤ _ at ht
    have hmono := E.ratio_mono_on_subsets hcontained (Finset.filter_subset _ _)
    change ratio (P.filter (fun p => p ≤ resolutionCutoff D)) ≤ _ at hmono
    linarith
  have hsmall : (3:ℚ)/(2:ℚ)^n < 1/(4*(D:ℚ)^2) :=
    modulus_below_root_gap (E.prefixRootProduct_pos H)
  by_contra! hlarge
  change resolutionExponent D ≤ max a e at hlarge
  have hbound : 1/(4*(D:ℚ)^2) ≤ 3/(2:ℚ)^n := by
    by_cases ha : resolutionExponent D ≤ a
    · have hg := E.prefix_uniform_five_root_gap H
      have hu := E.five_target_gap_le_tail_plus_source htail
      have hexp : n+1 ≤ a := by dsimp [n, resolutionExponent] at *; omega
      have he := source_error_le_modulus hexp
      change 1/(4*(D:ℚ)^2) ≤ _ at hg
      rw [show (3:ℚ)/(2:ℚ)^n = 2/(2:ℚ)^n+1/(2:ℚ)^n by ring]
      linarith
    · have he : resolutionExponent D ≤ e := by omega
      have hg := E.prefix_uniform_two_root_gap H
      have hu := E.two_target_gap_le_tail_plus_source htail
      have hexp : n+1 ≤ e := by dsimp [n, resolutionExponent] at *; omega
      have herr := source_error_le_modulus hexp
      change 1/(4*(D:ℚ)^2) ≤ _ at hg
      rw [show (3:ℚ)/(2:ℚ)^n = 2/(2:ℚ)^n+1/(2:ℚ)^n by ring]
      linarith
  exact (not_lt_of_ge hbound) hsmall

/-- Equality of complete prefixes is a special case of containment. -/
theorem source_exponents_lt_resolution_of_prefix_stable
    (E : ExactData a e P) (H : ℕ)
    (hstable : P.filter (fun p => p ≤ resolutionCutoff (E.prefixRootProduct H)) =
      P.filter (fun p => p ≤ H)) :
    max a e < resolutionExponent (E.prefixRootProduct H) :=
  E.source_exponents_lt_resolution_of_prefix_contained H hstable.subset

theorem forced_vertex_below_resolution (E : ExactData a e P) (H : ℕ)
    (hsource : resolutionExponent (E.prefixRootProduct H) ≤ max a e) :
    ∃ p ∈ P, H < p ∧ p ≤ resolutionCutoff (E.prefixRootProduct H) := by
  by_contra! hnone
  have hcontained : P.filter (fun p => p ≤ resolutionCutoff (E.prefixRootProduct H)) ⊆
      P.filter (fun p => p ≤ H) := by
    intro p hp
    obtain ⟨hpP, hpU⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hpP, ?_⟩
    by_contra! hpH
    exact (not_lt_of_ge hpU) (hnone p hpP hpH)
  exact (not_lt_of_ge hsource)
    (E.source_exponents_lt_resolution_of_prefix_contained H hcontained)

/-- All children of the least new vertex are unfilled roots of the
old prefix; true source roots cannot be consumed by a new parent. -/
theorem next_vertex_children_subset_boundary (E : ExactData a e P)
    {H p : ℕ} (hp : p ∈ P) (hpH : H < p)
    (hnext : ∀ r ∈ P, H < r → p ≤ r) :
    E.allForest.children p ⊆ E.allForest.lowerBoundaryRoots H := by
  intro q hq
  have hqP := E.allForest.children_mem hp hq
  have hqp := E.allForest.child_lt hp hq
  have hqH : q ≤ H := by
    by_contra! hqbig
    have := hnext q hqP hqbig
    omega
  exact (E.allForest.mem_lowerBoundaryRoots_iff H q).mpr
    ⟨hqP, hqH, p, hp, hpH, hq⟩

/-- Either a new actual smooth leaf appears, or a new vertex attaches
to one or more of the old boundary roots. The subset conclusion also
records that every one of its children is such a boundary root. -/
theorem forced_boundary_extension (E : ExactData a e P) (H : ℕ)
    (hsource : resolutionExponent (E.prefixRootProduct H) ≤ max a e) :
    ∃ p ∈ P, H < p ∧ p ≤ resolutionCutoff (E.prefixRootProduct H) ∧
      E.allForest.children p ⊆ E.allForest.lowerBoundaryRoots H := by
  classical
  obtain ⟨q, hqP, hqH, hqU⟩ := E.forced_vertex_below_resolution H hsource
  let S := P.filter (fun r => H < r)
  have hne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqP, hqH⟩⟩
  let p := S.min' hne
  have hpmem : p ∈ S := Finset.min'_mem S hne
  obtain ⟨hpP, hpH⟩ := Finset.mem_filter.mp hpmem
  have hnext : ∀ r ∈ P, H < r → p ≤ r := by
    intro r hr hrH
    exact Finset.min'_le S r (Finset.mem_filter.mpr ⟨hr, hrH⟩)
  exact ⟨p, hpP, hpH, (hnext q hqP hqH).trans hqU,
    E.next_vertex_children_subset_boundary hpP hpH hnext⟩

#print axioms ratio_mono_on_subsets
#print axioms abundance_tail_explicit_modulus
#print axioms source_exponents_lt_resolution_of_prefix_contained
#print axioms source_exponents_lt_resolution_of_prefix_stable
#print axioms forced_vertex_below_resolution
#print axioms next_vertex_children_subset_boundary
#print axioms forced_boundary_extension

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Phase9.PrefixResolution.modulus_below_root_gap
#print axioms Erdos1052Phase9.PrefixResolution.source_error_le_modulus
