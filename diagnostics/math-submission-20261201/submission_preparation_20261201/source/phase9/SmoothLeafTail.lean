/- SPDX-License-Identifier: Apache-2.0 -/
import ForestReciprocalTail

/-!
# Reciprocal tails charged to the actual smooth leaves

The upper cutoff forest has two kinds of leaves: original large leaves,
and boundary vertices. A boundary vertex has a child which is a root of
the small prefix. Unique parenthood makes this assignment injective.
Thus the number of boundary leaves is at most the number of small leaves.
-/

open scoped BigOperators

namespace Erdos1052Forest.NatForest

noncomputable def lowerForest (F : NatForest) (T : ℕ) : NatForest where
  nodes := F.nodes.filter (fun p => p ≤ T)
  children := F.children
  children_mem := by
    intro p hp q hq
    obtain ⟨hpF, hpT⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨F.children_mem hpF hq,
      le_trans (F.child_lt hpF hq).le hpT⟩
  child_lt := by
    intro p q hp hq
    exact F.child_lt (Finset.mem_filter.mp hp).1 hq
  unique_parent := by
    intro p r q hp hr hqp hqr
    exact F.unique_parent (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1
      hqp hqr

@[simp] theorem lowerForest_nodes (F : NatForest) (T : ℕ) :
    (F.lowerForest T).nodes = F.nodes.filter (fun p => p ≤ T) := rfl

@[simp] theorem lowerForest_children (F : NatForest) (T p : ℕ) :
    (F.lowerForest T).children p = F.children p := rfl

theorem lowerForest_leaves (F : NatForest) (T : ℕ) :
    (F.lowerForest T).leaves = F.leaves.filter (fun p => p ≤ T) := by
  classical
  ext p
  simp only [mem_leaves, lowerForest_nodes, lowerForest_children, Finset.mem_filter]
  tauto

theorem large_leaves_subset_upper_leaves (F : NatForest) (T : ℕ) :
    F.leaves.filter (fun p => T < p) ⊆ (F.upperForest T).leaves := by
  intro p hp
  obtain ⟨hpleaf, hpT⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpF, hc⟩ := mem_leaves.mp hpleaf
  apply mem_leaves.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hpF, hpT⟩, ?_⟩
  simp [hc]

/-- The new leaves created above a cutoff inject into the roots of the
lower prefix, which has exactly the original leaves at or below T. -/
theorem upper_boundary_leaves_card_le_small_leaves (F : NatForest) (T : ℕ) :
    ((F.upperForest T).leaves \ F.leaves.filter (fun p => T < p)).card ≤
      (F.leaves.filter (fun p => p ≤ T)).card := by
  classical
  let boundary := (F.upperForest T).leaves \ F.leaves.filter (fun p => T < p)
  have hb {p : ℕ} (hp : p ∈ boundary) :
      p ∈ F.nodes ∧ T < p ∧ F.children p ≠ ∅ ∧
        ∀ q ∈ F.children p, q ≤ T := by
    obtain ⟨hupper, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpn, hcut⟩ := mem_leaves.mp hupper
    obtain ⟨hpF, hpT⟩ := Finset.mem_filter.mp hpn
    refine ⟨hpF, hpT, ?_, ?_⟩
    · intro hempty
      exact hnot (Finset.mem_filter.mpr ⟨mem_leaves.mpr ⟨hpF, hempty⟩, hpT⟩)
    · intro q hq
      by_contra! hbig
      have hqin : q ∈ (F.upperForest T).children p := Finset.mem_filter.mpr ⟨hq, hbig⟩
      rw [hcut] at hqin
      simp at hqin
  have hne (p : ℕ) (hp : p ∈ boundary) : (F.children p).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (hb hp).2.2.1
  let select (p : ℕ) : ℕ := if hp : p ∈ boundary then (hne p hp).choose else 0
  have hs (p : ℕ) (hp : p ∈ boundary) : select p ∈ F.children p := by
    simp only [select, dif_pos hp]
    exact (hne p hp).choose_spec
  have ht (p : ℕ) (hp : p ∈ boundary) : select p ∈ (F.lowerForest T).roots := by
    have hdata := hb hp
    apply mem_roots.mpr
    refine ⟨Finset.mem_filter.mpr ⟨F.children_mem hdata.1 (hs p hp),
      hdata.2.2.2 _ (hs p hp)⟩, ?_⟩
    intro r hr hqr
    obtain ⟨hrF, hrT⟩ := Finset.mem_filter.mp hr
    have heq := F.unique_parent hdata.1 hrF (hs p hp) hqr
    subst r
    omega
  have hinj : Set.InjOn select (boundary : Set ℕ) := by
    intro p hp r hr heq
    apply F.unique_parent (hb hp).1 (hb hr).1 (hs p hp)
    rw [heq]
    exact hs r hr
  have hcard : boundary.card ≤ (F.lowerForest T).roots.card :=
    Finset.card_le_card_of_injOn select ht hinj
  have hleaf := (F.lowerForest T).card_roots_le_card_leaves
  rw [F.lowerForest_leaves] at hleaf
  exact hcard.trans hleaf

theorem reciprocal_mass_le_twice_leaf_mass (F : NatForest)
    (hlabel : ∀ p ∈ F.nodes, 1 < p)
    (hscale : ∀ p ∈ F.nodes, ∀ q ∈ F.children p, 2*(q-1) ≤ p-1) :
    (∑ p ∈ F.nodes, (1:ℚ)/(p:ℚ)) ≤
      2*∑ p ∈ F.leaves, (1:ℚ)/((p:ℚ)-1) := by
  let w : ℕ → ℚ := fun p => 1/((p:ℚ)-1)
  have hpos (p : ℕ) (hp : p ∈ F.nodes) : 0 < (p:ℚ)-1 := by
    have := hlabel p hp
    exact_mod_cast (show 0 < (p:ℤ)-1 by omega)
  have hdouble : ∀ p ∈ F.nodes, ∀ q ∈ F.children p, 2*w p ≤ w q := by
    intro p hp q hq
    have hqn := F.children_mem hp hq
    have hscaleN := hscale p hp q hq
    have hpp := hlabel p hp
    have hqp := hlabel q hqn
    have hscaleQ : 2*((q:ℚ)-1) ≤ (p:ℚ)-1 := by
      have hc : (2:ℚ)*((q-1:ℕ):ℚ) ≤ ((p-1:ℕ):ℚ) := by exact_mod_cast hscaleN
      simpa only [Nat.cast_sub hpp.le, Nat.cast_sub hqp.le, Nat.cast_one] using hc
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (hpos p hp) (hpos q hqn)).mpr
    simpa using hscaleQ
  have htotal := F.sum_weight_le_twice_leaf_sum w
    (fun p hp => (div_pos (by norm_num) (hpos p hp)).le) hdouble
  apply le_trans _ htotal
  apply Finset.sum_le_sum
  intro p hp
  have hpp : 0 < (p:ℚ) := by have := hpos p hp; linarith
  apply (div_le_div_iff₀ hpp (hpos p hp)).mpr
  linarith

/-- Finite tail estimate independent of the total number of large leaves.
Only the small-leaf count and the weighted large-leaf tail occur. -/
theorem reciprocal_tail_le_small_and_large_leaves (F : NatForest)
    {T : ℕ} (hT : 0 < T)
    (hlabel : ∀ p ∈ F.nodes, 1 < p)
    (hscale : ∀ p ∈ F.nodes, ∀ q ∈ F.children p, 2*(q-1) ≤ p-1) :
    (∑ p ∈ F.nodes.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2 * (((F.leaves.filter (fun p => p ≤ T)).card:ℚ)/(T:ℚ) +
        ∑ p ∈ F.leaves.filter (fun p => T < p), (1:ℚ)/((p:ℚ)-1)) := by
  classical
  let G := F.upperForest T
  let large := F.leaves.filter (fun p => T < p)
  let boundary := G.leaves \ large
  let w : ℕ → ℚ := fun p => 1/((p:ℚ)-1)
  have hsub : large ⊆ G.leaves := F.large_leaves_subset_upper_leaves T
  have hpartition : (∑ p ∈ boundary, w p) + ∑ p ∈ large, w p =
      ∑ p ∈ G.leaves, w p := Finset.sum_sdiff hsub
  have hweight : ∀ p ∈ boundary, w p ≤ (1:ℚ)/(T:ℚ) := by
    intro p hp
    have hpG := G.leaves_subset_nodes (Finset.mem_sdiff.mp hp).1
    have hpT : T < p := (Finset.mem_filter.mp hpG).2
    have hTp : (T:ℚ) ≤ (p:ℚ)-1 := by
      exact_mod_cast (show (T:ℤ) ≤ (p:ℤ)-1 by omega)
    have hTq : 0 < (T:ℚ) := by exact_mod_cast hT
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith : 0 < (p:ℚ)-1) hTq).mpr
    simpa using hTp
  have hbsum : (∑ p ∈ boundary, w p) ≤ (boundary.card:ℚ)/(T:ℚ) := by
    calc
      _ ≤ ∑ _p ∈ boundary, (1:ℚ)/(T:ℚ) := Finset.sum_le_sum hweight
      _ = _ := by simp [div_eq_mul_inv]
  have hcardN := F.upper_boundary_leaves_card_le_small_leaves T
  have hcard : (boundary.card:ℚ) ≤ ((F.leaves.filter (fun p => p ≤ T)).card:ℚ) := by
    exact_mod_cast hcardN
  have hcarddiv := (div_le_div_iff_of_pos_right (by exact_mod_cast hT : 0 < (T:ℚ))).mpr hcard
  have hmass := G.reciprocal_mass_le_twice_leaf_mass
    (fun p hp => hlabel p (Finset.mem_filter.mp hp).1)
    (fun p hp q hq => hscale p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  change (∑ p ∈ G.nodes, (1:ℚ)/(p:ℚ)) ≤ _
  dsimp only [w] at hpartition hbsum
  linarith

end Erdos1052Forest.NatForest

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem reciprocal_tail_le_actual_leaf_split (E : ExactData a e P)
    {T : ℕ} (hT : 0 < T) :
    (∑ p ∈ P.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2 * (((E.allForest.leaves.filter (fun p => p ≤ T)).card:ℚ)/(T:ℚ) +
        ∑ p ∈ E.allForest.leaves.filter (fun p => T < p), (1:ℚ)/((p:ℚ)-1)) := by
  exact E.allForest.reciprocal_tail_le_small_and_large_leaves hT
    (fun p hp => (E.ordinary p hp).1.one_lt)
    (fun _ hp _ hq => E.child_doubling_scale hp hq)

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Forest.NatForest.lowerForest_leaves
#print axioms Erdos1052Forest.NatForest.upper_boundary_leaves_card_le_small_leaves
#print axioms Erdos1052Forest.NatForest.reciprocal_mass_le_twice_leaf_mass
#print axioms Erdos1052Forest.NatForest.reciprocal_tail_le_small_and_large_leaves
#print axioms Erdos1052Phase3.ExactData.reciprocal_tail_le_actual_leaf_split
