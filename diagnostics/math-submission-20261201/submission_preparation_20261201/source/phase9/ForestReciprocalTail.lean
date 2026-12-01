/- SPDX-License-Identifier: Apache-2.0 -/
import ExactForestCutoff
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Finite reciprocal tails for decreasing forests

The tail is proved using one selected child per internal vertex and
finite sums. No infinite path, series, product, or analytic limit occurs.
-/

open scoped BigOperators

namespace Erdos1052Forest.NatForest

/-- The induced forest of labels strictly above T. -/
noncomputable def upperForest (F : NatForest) (T : ℕ) : NatForest where
  nodes := F.nodes.filter (fun p => T < p)
  children := fun p => (F.children p).filter (fun q => T < q)
  children_mem := by
    intro p hp q hq
    obtain ⟨hpn, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqc, hqT⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨F.children_mem hpn hqc, hqT⟩
  child_lt := by
    intro p q hp hq
    exact F.child_lt (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
  unique_parent := by
    intro p r q hp hr hqp hqr
    exact F.unique_parent (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hqp).1 (Finset.mem_filter.mp hqr).1

@[simp] theorem upperForest_nodes (F : NatForest) (T : ℕ) :
    (F.upperForest T).nodes = F.nodes.filter (fun p => T < p) := rfl

@[simp] theorem upperForest_children (F : NatForest) (T p : ℕ) :
    (F.upperForest T).children p = (F.children p).filter (fun q => T < q) := rfl

theorem upperForest_roots_subset (F : NatForest) (T : ℕ) :
    (F.upperForest T).roots ⊆ F.roots := by
  intro q hq
  obtain ⟨hqn, hroot⟩ := mem_roots.mp hq
  obtain ⟨hqF, hqT⟩ := Finset.mem_filter.mp hqn
  apply mem_roots.mpr
  refine ⟨hqF, ?_⟩
  intro p hp hqp
  have hpT := hqT.trans (F.child_lt hp hqp)
  exact hroot p (Finset.mem_filter.mpr ⟨hp, hpT⟩)
    (Finset.mem_filter.mpr ⟨hqp, hqT⟩)

theorem upperForest_nonLeaves_subset (F : NatForest) (T : ℕ) :
    (F.upperForest T).nonLeaves ⊆ F.nonLeaves := by
  intro p hp
  obtain ⟨hpn, hne⟩ := mem_nonLeaves.mp hp
  refine mem_nonLeaves.mpr ⟨(Finset.mem_filter.mp hpn).1, ?_⟩
  intro h
  apply hne
  simp only [upperForest_children, h, Finset.filter_empty]

/-- Passing to an upward-closed subset cannot increase the number of leaves.
The proof uses only excess-child counts and root inclusion. -/
theorem upperForest_leaves_card_le (F : NatForest) (T : ℕ) :
    (F.upperForest T).leaves.card ≤ F.leaves.card := by
  have hroots := Finset.card_le_card (F.upperForest_roots_subset T)
  have hsum :
      (∑ p ∈ (F.upperForest T).nonLeaves, (((F.upperForest T).children p).card-1)) ≤
      ∑ p ∈ F.nonLeaves, ((F.children p).card-1) := by
    calc
      _ ≤ ∑ p ∈ (F.upperForest T).nonLeaves, ((F.children p).card-1) := by
        apply Finset.sum_le_sum
        intro p _
        exact Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (F.upperForest_nonLeaves_subset T) (fun _ _ _ => Nat.zero_le _)
  have hF := F.sum_extra_children_add_card_roots
  have hG := (F.upperForest T).sum_extra_children_add_card_roots
  omega

/-- In a forest, a nonnegative weight that at least doubles on descent
has total mass at most twice its leaf mass. -/
theorem sum_weight_le_twice_leaf_sum (F : NatForest) (w : ℕ → ℚ)
    (hpos : ∀ p ∈ F.nodes, 0 ≤ w p)
    (hdouble : ∀ p ∈ F.nodes, ∀ q ∈ F.children p, 2*w p ≤ w q) :
    (∑ p ∈ F.nodes, w p) ≤ 2*∑ p ∈ F.leaves, w p := by
  classical
  have hne (p : ℕ) (hp : p ∈ F.nonLeaves) : (F.children p).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mem_nonLeaves.mp hp).2
  let select (p : ℕ) : ℕ := if hp : p ∈ F.nonLeaves then (hne p hp).choose else 0
  have hselect (p : ℕ) (hp : p ∈ F.nonLeaves) : select p ∈ F.children p := by
    simp only [select, dif_pos hp]
    exact (hne p hp).choose_spec
  have hinj : Set.InjOn select (F.nonLeaves : Set ℕ) := by
    intro p hp q hq heq
    apply F.unique_parent (mem_nonLeaves.mp hp).1 (mem_nonLeaves.mp hq).1
      (hselect p hp)
    rw [heq]
    exact hselect q hq
  have hsub : F.nonLeaves.image select ⊆ F.nodes := by
    intro q hq
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq
    rw [← heq]
    exact F.children_mem (mem_nonLeaves.mp hp).1 (hselect p hp)
  have hsum : 2*(∑ p ∈ F.nonLeaves, w p) ≤ ∑ p ∈ F.nodes, w p := by
    calc
      2*(∑ p ∈ F.nonLeaves, w p) = ∑ p ∈ F.nonLeaves, 2*w p :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ F.nonLeaves, w (select p) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hdouble p (mem_nonLeaves.mp hp).1 _ (hselect p hp)
      _ = ∑ q ∈ F.nonLeaves.image select, w q := (Finset.sum_image hinj).symm
      _ ≤ ∑ p ∈ F.nodes, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => hpos p hp)
  have hpartition : (∑ p ∈ F.nonLeaves, w p)+(∑ p ∈ F.leaves, w p) =
      ∑ p ∈ F.nodes, w p := by
    simpa only [nonLeaves, leaves, not_not] using
      (Finset.sum_filter_add_sum_filter_not F.nodes (fun p => F.children p ≠ ∅) w)
  linarith

/-- The reciprocal tail estimate with the original leaf count. -/
theorem reciprocal_tail_le (F : NatForest) {T : ℕ} (hT : 0 < T)
    (hlabel : ∀ p ∈ F.nodes, 1 < p)
    (hscale : ∀ p ∈ F.nodes, ∀ q ∈ F.children p, 2*(q-1) ≤ p-1) :
    (∑ p ∈ F.nodes.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2*(F.leaves.card:ℚ)/(T:ℚ) := by
  let G := F.upperForest T
  let w : ℕ → ℚ := fun p => 1/((p:ℚ)-1)
  have hG (p : ℕ) (hp : p ∈ G.nodes) : p ∈ F.nodes ∧ T < p := Finset.mem_filter.mp hp
  have hpos (p : ℕ) (hp : p ∈ G.nodes) : 0 < (p:ℚ)-1 := by
    have := hlabel p (hG p hp).1
    exact_mod_cast (show 0 < (p:ℤ)-1 by omega)
  have hdouble : ∀ p ∈ G.nodes, ∀ q ∈ G.children p, 2*w p ≤ w q := by
    intro p hp q hq
    have hqG := G.children_mem hp hq
    have hscaleN := hscale p (hG p hp).1 q (Finset.mem_filter.mp hq).1
    have hpp := hlabel p (hG p hp).1
    have hqp := hlabel q (hG q hqG).1
    have hscaleQ : 2*((q:ℚ)-1) ≤ (p:ℚ)-1 := by
      have hc : (2:ℚ)*((q-1:ℕ):ℚ) ≤ ((p-1:ℕ):ℚ) := by exact_mod_cast hscaleN
      simpa only [Nat.cast_sub hpp.le, Nat.cast_sub hqp.le, Nat.cast_one] using hc
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (hpos p hp) (hpos q hqG)).mpr
    simpa using hscaleQ
  have htotal := G.sum_weight_le_twice_leaf_sum w
    (fun p hp => (div_pos (by norm_num) (hpos p hp)).le) hdouble
  have hleafsum : (∑ p ∈ G.leaves, w p) ≤ (G.leaves.card:ℚ)/(T:ℚ) := by
    calc
      (∑ p ∈ G.leaves, w p) ≤ ∑ _p ∈ G.leaves, (1:ℚ)/(T:ℚ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpG := G.leaves_subset_nodes hp
        have hTp : (T:ℚ) ≤ (p:ℚ)-1 := by
          have := (hG p hpG).2
          exact_mod_cast (show (T:ℤ) ≤ (p:ℤ)-1 by omega)
        apply (div_le_div_iff₀ (hpos p hpG) (by exact_mod_cast hT)).mpr
        simpa using hTp
      _ = _ := by simp [div_eq_mul_inv]
  have hL : (G.leaves.card:ℚ) ≤ (F.leaves.card:ℚ) := by
    exact_mod_cast F.upperForest_leaves_card_le T
  calc
    _ ≤ ∑ p ∈ G.nodes, w p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpG : p ∈ G.nodes := hp
      have hpp : 0 < (p:ℚ) := by have := hpos p hpG; linarith
      apply (div_le_div_iff₀ hpp (hpos p hpG)).mpr
      linarith
    _ ≤ 2*∑ p ∈ G.leaves, w p := htotal
    _ ≤ 2*((G.leaves.card:ℚ)/(T:ℚ)) := mul_le_mul_of_nonneg_left hleafsum (by norm_num)
    _ ≤ 2*((F.leaves.card:ℚ)/(T:ℚ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_iff_of_pos_right (by exact_mod_cast hT)).mpr hL
    _ = _ := by ring

end Erdos1052Forest.NatForest

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem child_doubling_scale (E : ExactData a e P) {p q : ℕ}
    (hp : p ∈ P) (hq : q ∈ E.allForest.children p) :
    2*(q-1) ≤ p-1 := by
  obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
  have ho := (E.ordinary p hp).1.odd_of_ne_two (E.ordinary p hp).2.1
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ho.add_one
  have hboth : q*2 ∣ p+1 :=
    Nat.Prime.dvd_mul_of_dvd_ne hqo.2.1 hqo.1 Nat.prime_two hqd h2
  have hle := Nat.le_of_dvd (by omega : 0 < p+1) hboth
  omega

/-- The exact finite reciprocal tail estimate for the full ordinary-prime
set of ExactData, with both source components already included. -/
theorem reciprocal_tail_le (E : ExactData a e P) {T : ℕ} (hT : 0 < T) :
    (∑ p ∈ P.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2*(E.Ltotal:ℚ)/(T:ℚ) := by
  have h := E.allForest.reciprocal_tail_le hT
    (fun p hp => (E.ordinary p hp).1.one_lt)
    (fun _ hp _ hq => E.child_doubling_scale hp hq)
  simpa only [allForest_nodes, allForest_leaves, Ltotal] using h

theorem reciprocal_tail_le_of_leaves_le (E : ExactData a e P)
    {T L0 : ℕ} (hT : 0 < T) (hL : E.Ltotal ≤ L0) :
    (∑ p ∈ P.filter (fun p => T < p), (1:ℚ)/(p:ℚ)) ≤
      2*(L0:ℚ)/(T:ℚ) := by
  apply E.reciprocal_tail_le hT |>.trans
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hT)).mpr
  have hlq : (E.Ltotal:ℚ) ≤ (L0:ℚ) := by exact_mod_cast hL
  linarith

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Forest.NatForest.upperForest_leaves_card_le
#print axioms Erdos1052Forest.NatForest.sum_weight_le_twice_leaf_sum
#print axioms Erdos1052Forest.NatForest.reciprocal_tail_le
#print axioms Erdos1052Phase3.ExactData.child_doubling_scale
#print axioms Erdos1052Phase3.ExactData.reciprocal_tail_le
#print axioms Erdos1052Phase3.ExactData.reciprocal_tail_le_of_leaves_le
