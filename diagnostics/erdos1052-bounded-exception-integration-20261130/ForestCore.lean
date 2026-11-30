/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Finite decreasing forests

Every child belongs to the finite vertex set, decreases its natural label,
and has at most one parent. Roots and leaves are defined from the child
relation. No leaf count or branching conclusion is a structure field.
-/

namespace Erdos1052Forest

structure NatForest where
  nodes : Finset ℕ
  children : ℕ → Finset ℕ
  children_mem : ∀ {p}, p ∈ nodes → children p ⊆ nodes
  child_lt : ∀ {p q}, p ∈ nodes → q ∈ children p → q < p
  unique_parent : ∀ {p p' q}, p ∈ nodes → p' ∈ nodes →
    q ∈ children p → q ∈ children p' → p = p'

namespace NatForest

noncomputable section

def roots (F : NatForest) : Finset ℕ := by
  classical
  exact F.nodes.filter (fun q => ∀ p ∈ F.nodes, q ∉ F.children p)

def leaves (F : NatForest) : Finset ℕ := by
  classical
  exact F.nodes.filter (fun p => F.children p = ∅)

def nonLeaves (F : NatForest) : Finset ℕ := by
  classical
  exact F.nodes.filter (fun p => F.children p ≠ ∅)

@[simp] theorem mem_roots {F : NatForest} {q : ℕ} :
    q ∈ F.roots ↔ q ∈ F.nodes ∧ ∀ p ∈ F.nodes, q ∉ F.children p := by
  classical
  simp [roots]

@[simp] theorem mem_leaves {F : NatForest} {p : ℕ} :
    p ∈ F.leaves ↔ p ∈ F.nodes ∧ F.children p = ∅ := by
  classical
  simp [leaves]

@[simp] theorem mem_nonLeaves {F : NatForest} {p : ℕ} :
    p ∈ F.nonLeaves ↔ p ∈ F.nodes ∧ F.children p ≠ ∅ := by
  classical
  simp [nonLeaves]

theorem roots_subset_nodes (F : NatForest) : F.roots ⊆ F.nodes := by
  intro p hp
  exact (mem_roots.mp hp).1

theorem leaves_subset_nodes (F : NatForest) : F.leaves ⊆ F.nodes := by
  intro p hp
  exact (mem_leaves.mp hp).1

theorem root_not_child {F : NatForest} {p r : ℕ}
    (hr : r ∈ F.roots) (hp : p ∈ F.nodes) : r ∉ F.children p :=
  (mem_roots.mp hr).2 p hp

theorem children_pairwise_disjoint (F : NatForest) :
    (F.nodes : Set ℕ).PairwiseDisjoint F.children := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro r hrp hrq
  exact hpq (F.unique_parent hp hq hrp hrq)

theorem biUnion_children (F : NatForest) :
    F.nodes.biUnion F.children = F.nodes \ F.roots := by
  classical
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, mem_roots]
  constructor
  · rintro ⟨p, hp, hqp⟩
    exact ⟨F.children_mem hp hqp, fun h => h.2 p hp hqp⟩
  · rintro ⟨hq, hn⟩
    by_contra! h
    exact hn ⟨hq, h⟩

theorem sum_card_children_add_card_roots (F : NatForest) :
    (∑ p ∈ F.nodes, (F.children p).card) + F.roots.card = F.nodes.card := by
  classical
  rw [← Finset.card_biUnion F.children_pairwise_disjoint, F.biUnion_children]
  exact Finset.card_sdiff_add_card_eq_card F.roots_subset_nodes

theorem card_nonLeaves_add_card_leaves (F : NatForest) :
    F.nonLeaves.card + F.leaves.card = F.nodes.card := by
  classical
  simpa only [nonLeaves, leaves, not_not] using
    (Finset.card_filter_add_card_filter_not (s := F.nodes)
      (fun p => F.children p ≠ ∅))

theorem sum_card_children_nonLeaves (F : NatForest) :
    (∑ p ∈ F.nonLeaves, (F.children p).card) =
      ∑ p ∈ F.nodes, (F.children p).card := by
  classical
  apply Finset.sum_subset
  · intro p hp
    exact (mem_nonLeaves.mp hp).1
  · intro p hp hn
    have hzero : F.children p = ∅ := by
      by_contra h
      exact hn (mem_nonLeaves.mpr ⟨hp, h⟩)
    simp [hzero]

theorem card_nonLeaves_le_sum_card_children (F : NatForest) :
    F.nonLeaves.card ≤ ∑ p ∈ F.nodes, (F.children p).card := by
  classical
  rw [← F.sum_card_children_nonLeaves, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  have hne := (mem_nonLeaves.mp hp).2
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  omega

theorem card_roots_le_card_leaves (F : NatForest) :
    F.roots.card ≤ F.leaves.card := by
  have he := F.sum_card_children_add_card_roots
  have hn := F.card_nonLeaves_add_card_leaves
  have hi := F.card_nonLeaves_le_sum_card_children
  omega

theorem children_card_le_one_of_card_roots_eq_card_leaves (F : NatForest)
    (heq : F.roots.card = F.leaves.card) {p : ℕ} (hp : p ∈ F.nodes) :
    (F.children p).card ≤ 1 := by
  classical
  by_contra! hbig
  have hpn : p ∈ F.nonLeaves := by
    apply mem_nonLeaves.mpr
    refine ⟨hp, ?_⟩
    intro hempty
    simp [hempty] at hbig
  have hstrict : (∑ _ ∈ F.nonLeaves, 1) <
      ∑ q ∈ F.nonLeaves, (F.children q).card := by
    apply Finset.sum_lt_sum
    · intro q hq
      have hne := (mem_nonLeaves.mp hq).2
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    · exact ⟨p, hpn, hbig⟩
  rw [F.sum_card_children_nonLeaves] at hstrict
  rw [← Finset.card_eq_sum_ones] at hstrict
  have he := F.sum_card_children_add_card_roots
  have hn := F.card_nonLeaves_add_card_leaves
  omega

theorem children_card_le_one_of_card_leaves_le_two (F : NatForest)
    (hr : F.roots.card = 2) (hl : F.leaves.card ≤ 2)
    {p : ℕ} (hp : p ∈ F.nodes) : (F.children p).card ≤ 1 := by
  apply F.children_card_le_one_of_card_roots_eq_card_leaves ?_ hp
  have h := F.card_roots_le_card_leaves
  omega

/-- Delete a root. Its children become roots, with every remaining child
set kept exactly as it was. -/
def eraseRoot (F : NatForest) (r : ℕ) (hr : r ∈ F.roots) : NatForest where
  nodes := F.nodes.erase r
  children := F.children
  children_mem := by
    intro p hp q hq
    have hpn := (Finset.mem_erase.mp hp).2
    apply Finset.mem_erase.mpr
    refine ⟨?_, F.children_mem hpn hq⟩
    intro heq
    subst q
    exact F.root_not_child hr hpn hq
  child_lt := by
    intro p q hp hq
    exact F.child_lt (Finset.mem_erase.mp hp).2 hq
  unique_parent := by
    intro p p' q hp hp' hq hq'
    exact F.unique_parent (Finset.mem_erase.mp hp).2
      (Finset.mem_erase.mp hp').2 hq hq'

@[simp] theorem eraseRoot_nodes (F : NatForest) (r : ℕ) (hr : r ∈ F.roots) :
    (F.eraseRoot r hr).nodes = F.nodes.erase r := rfl

@[simp] theorem eraseRoot_children (F : NatForest) (r : ℕ) (hr : r ∈ F.roots)
    (p : ℕ) : (F.eraseRoot r hr).children p = F.children p := rfl

theorem eraseRoot_roots (F : NatForest) (r : ℕ) (hr : r ∈ F.roots) :
    (F.eraseRoot r hr).roots = F.roots.erase r ∪ F.children r := by
  classical
  have hrn := F.roots_subset_nodes hr
  ext q
  constructor
  · intro hq
    obtain ⟨hqn, hparent⟩ := mem_roots.mp hq
    have hqne : q ≠ r := (Finset.mem_erase.mp hqn).1
    have hqmem : q ∈ F.nodes := (Finset.mem_erase.mp hqn).2
    apply Finset.mem_union.mpr
    by_cases hchild : q ∈ F.children r
    · exact Or.inr hchild
    · left
      apply Finset.mem_erase.mpr
      refine ⟨hqne, mem_roots.mpr ⟨hqmem, ?_⟩⟩
      intro p hp hqp
      by_cases hpr : p = r
      · subst p
        exact hchild hqp
      · exact hparent p (Finset.mem_erase.mpr ⟨hpr, hp⟩) hqp
  · intro hq
    rcases Finset.mem_union.mp hq with hold | hchild
    · obtain ⟨hqne, hroot⟩ := Finset.mem_erase.mp hold
      obtain ⟨hqmem, hnoparent⟩ := mem_roots.mp hroot
      apply mem_roots.mpr
      refine ⟨Finset.mem_erase.mpr ⟨hqne, hqmem⟩, ?_⟩
      intro p hp
      exact hnoparent p (Finset.mem_erase.mp hp).2
    · apply mem_roots.mpr
      refine ⟨?_, ?_⟩
      · apply Finset.mem_erase.mpr
        exact ⟨Nat.ne_of_lt (F.child_lt hrn hchild), F.children_mem hrn hchild⟩
      · intro p hp hqp
        exact (Finset.mem_erase.mp hp).1
          (F.unique_parent (Finset.mem_erase.mp hp).2 hrn hqp hchild)

theorem eraseRoot_leaves (F : NatForest) (r : ℕ) (hr : r ∈ F.roots) :
    (F.eraseRoot r hr).leaves = F.leaves.erase r := by
  classical
  ext q
  simp only [mem_leaves, eraseRoot_nodes, eraseRoot_children, Finset.mem_erase]
  tauto

theorem eraseRoot_leaves_card_le (F : NatForest) (r : ℕ) (hr : r ∈ F.roots) :
    (F.eraseRoot r hr).leaves.card ≤ F.leaves.card := by
  rw [F.eraseRoot_leaves r hr]
  exact Finset.card_erase_le

theorem eraseRoot_roots_of_singleton (F : NatForest) (r : ℕ)
    (hroots : F.roots = {r}) :
    (F.eraseRoot r (by simp [hroots])).roots = F.children r := by
  rw [F.eraseRoot_roots, hroots]
  simp

/-- Reflexive downward reachability through actual child edges. -/
inductive Desc (F : NatForest) : ℕ → ℕ → Prop where
  | refl {p : ℕ} (hp : p ∈ F.nodes) : Desc F p p
  | step {p q r : ℕ} (hpq : Desc F p q) (hqr : r ∈ F.children q) : Desc F p r

theorem Desc.source_mem {F : NatForest} {p q : ℕ} (h : F.Desc p q) :
    p ∈ F.nodes := by
  induction h with
  | refl hp => exact hp
  | step _ _ ih => exact ih

theorem Desc.target_mem {F : NatForest} {p q : ℕ} (h : F.Desc p q) :
    q ∈ F.nodes := by
  induction h with
  | refl hp => exact hp
  | step _ hchild ih => exact F.children_mem ih hchild

theorem Desc.trans {F : NatForest} {p q r : ℕ}
    (hpq : F.Desc p q) (hqr : F.Desc q r) : F.Desc p r := by
  induction hqr with
  | refl _ => exact hpq
  | step _ hchild ih => exact Desc.step ih hchild

theorem Desc.le {F : NatForest} {p q : ℕ} (h : F.Desc p q) : q ≤ p := by
  induction h with
  | refl _ => exact le_rfl
  | step hpath hchild ih =>
    exact (Nat.le_of_lt (F.child_lt hpath.target_mem hchild)).trans ih

theorem exists_descendant_leaf (F : NatForest) {p : ℕ} (hp : p ∈ F.nodes) :
    ∃ l ∈ F.leaves, F.Desc p l := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hempty : F.children p = ∅
    · exact ⟨p, mem_leaves.mpr ⟨hp, hempty⟩, Desc.refl hp⟩
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨l, hl, hql⟩ := ih q (F.child_lt hp hq) (F.children_mem hp hq)
      exact ⟨l, hl, (Desc.step (Desc.refl hp) hq).trans hql⟩

theorem roots_eq_of_common_descendant {F : NatForest} {r s p : ℕ}
    (hr : r ∈ F.roots) (hs : s ∈ F.roots)
    (hrp : F.Desc r p) (hsp : F.Desc s p) : r = s := by
  induction hrp with
  | refl hp =>
    cases hsp with
    | refl _ => rfl
    | step hpath hchild =>
      exact False.elim (F.root_not_child hr hpath.target_mem hchild)
  | @step p q hpath hchild ih =>
    cases hsp with
    | refl _ =>
      exact False.elim (F.root_not_child hs hpath.target_mem hchild)
    | @step q' _ hpath' hchild' =>
      have heq := F.unique_parent hpath.target_mem hpath'.target_mem hchild hchild'
      subst q'
      exact ih hpath'

def descendantLeaves (F : NatForest) (p : ℕ) : Finset ℕ := by
  classical
  exact F.leaves.filter (F.Desc p)

theorem descendantLeaves_nonempty (F : NatForest) {p : ℕ} (hp : p ∈ F.nodes) :
    (F.descendantLeaves p).Nonempty := by
  classical
  obtain ⟨l, hl, hpl⟩ := F.exists_descendant_leaf hp
  exact ⟨l, Finset.mem_filter.mpr ⟨hl, hpl⟩⟩

theorem disjoint_descendantLeaves_of_distinct_roots {F : NatForest} {r s : ℕ}
    (hr : r ∈ F.roots) (hs : s ∈ F.roots) (hrs : r ≠ s) :
    Disjoint (F.descendantLeaves r) (F.descendantLeaves s) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  exact hrs (F.roots_eq_of_common_descendant hr hs
    (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2)

theorem roots_nonempty_of_nodes_nonempty (F : NatForest) (h : F.nodes.Nonempty) :
    F.roots.Nonempty := by
  let r := F.nodes.max' h
  have hr : r ∈ F.nodes := Finset.max'_mem F.nodes h
  refine ⟨r, mem_roots.mpr ⟨hr, ?_⟩⟩
  intro p hp hchild
  have hlt := F.child_lt hp hchild
  have hle : p ≤ r := Finset.le_max' F.nodes p hp
  omega

end
end NatForest
end Erdos1052Forest
