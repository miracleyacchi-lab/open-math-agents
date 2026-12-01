/- SPDX-License-Identifier: Apache-2.0 -/
import ForestCore

/-!
# Charge exactly one vertex per leaf

Choose one child of every non-leaf. The roots, together with every unchosen
child, form a set whose cardinality is exactly the number of leaves.
The choice is arbitrary: selecting the largest child is a later application.
This counts extra children, not branching vertices.
-/

namespace Erdos1052Forest.NatForest

noncomputable section

theorem sum_extra_children_add_card_roots (F : NatForest) :
    (∑ p ∈ F.nonLeaves, ((F.children p).card - 1)) + F.roots.card =
      F.leaves.card := by
  classical
  have hs : (∑ p ∈ F.nonLeaves, ((F.children p).card - 1)) +
      F.nonLeaves.card = ∑ p ∈ F.nodes, (F.children p).card := by
    rw [← F.sum_card_children_nonLeaves]
    calc
      (∑ p ∈ F.nonLeaves, ((F.children p).card - 1)) + F.nonLeaves.card =
          ∑ p ∈ F.nonLeaves, ((F.children p).card - 1 + 1) := by
            simp [Finset.sum_add_distrib]
      _ = ∑ p ∈ F.nonLeaves, (F.children p).card := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpos := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (mem_nonLeaves.mp hp).2)
        omega
  have he := F.sum_card_children_add_card_roots
  have hn := F.card_nonLeaves_add_card_leaves
  omega

def extraChildren (F : NatForest) (select : ℕ → ℕ) : Finset ℕ :=
  F.nonLeaves.biUnion (fun p => (F.children p).erase (select p))

def chargedVertices (F : NatForest) (select : ℕ → ℕ) : Finset ℕ :=
  F.roots ∪ F.extraChildren select

theorem extra_children_pairwise_disjoint (F : NatForest) (select : ℕ → ℕ) :
    (F.nonLeaves : Set ℕ).PairwiseDisjoint
      (fun p => (F.children p).erase (select p)) := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro r hrp hrq
  exact hpq (F.unique_parent (mem_nonLeaves.mp hp).1
    (mem_nonLeaves.mp hq).1 (Finset.mem_of_mem_erase hrp)
      (Finset.mem_of_mem_erase hrq))

theorem roots_disjoint_extraChildren (F : NatForest) (select : ℕ → ℕ) :
    Disjoint F.roots (F.extraChildren select) := by
  apply Finset.disjoint_left.mpr
  intro q hroot hExtra
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hExtra
  exact F.root_not_child hroot (mem_nonLeaves.mp hp).1
    (Finset.mem_of_mem_erase hq)

theorem extraChildren_card (F : NatForest) (select : ℕ → ℕ)
    (hselect : ∀ p ∈ F.nonLeaves, select p ∈ F.children p) :
    (F.extraChildren select).card =
      ∑ p ∈ F.nonLeaves, ((F.children p).card - 1) := by
  rw [extraChildren, Finset.card_biUnion (F.extra_children_pairwise_disjoint select)]
  apply Finset.sum_congr rfl
  intro p hp
  exact Finset.card_erase_of_mem (hselect p hp)

theorem chargedVertices_card (F : NatForest) (select : ℕ → ℕ)
    (hselect : ∀ p ∈ F.nonLeaves, select p ∈ F.children p) :
    (F.chargedVertices select).card = F.leaves.card := by
  rw [chargedVertices, Finset.card_union_of_disjoint
    (F.roots_disjoint_extraChildren select), F.extraChildren_card select hselect]
  simpa only [Nat.add_comm] using F.sum_extra_children_add_card_roots

/-- Cut at every marked internal vertex. Unmarked internal vertices must
be unary. Marking all branches and all exceptional unary vertices gives
the critical frontier used by the reciprocal complexity budget. -/
def cutVertices (F : NatForest) (marked : Finset ℕ) : Finset ℕ :=
  F.roots ∪ marked.biUnion F.children

theorem cutVertices_card (F : NatForest) (marked : Finset ℕ)
    (hmarked : marked ⊆ F.nonLeaves)
    (hunary : ∀ p ∈ F.nonLeaves, p ∉ marked → (F.children p).card = 1) :
    (F.cutVertices marked).card = F.leaves.card + marked.card := by
  classical
  have hsum : (∑ p ∈ marked, ((F.children p).card - 1)) =
      ∑ p ∈ F.nonLeaves, ((F.children p).card - 1) := by
    apply Finset.sum_subset hmarked
    intro p hp hpm
    simp [hunary p hp hpm]
  have hsum' : (∑ p ∈ marked, ((F.children p).card - 1)) + marked.card =
      ∑ p ∈ marked, (F.children p).card := by
    calc
      (∑ p ∈ marked, ((F.children p).card - 1)) + marked.card =
          ∑ p ∈ marked, ((F.children p).card - 1 + 1) := by
            simp [Finset.sum_add_distrib]
      _ = ∑ p ∈ marked, (F.children p).card := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpos := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (mem_nonLeaves.mp (hmarked hp)).2)
        omega
  have hdis : Disjoint F.roots (marked.biUnion F.children) := by
    apply Finset.disjoint_left.mpr
    intro q hq hc
    obtain ⟨p, hp, hchild⟩ := Finset.mem_biUnion.mp hc
    exact F.root_not_child hq (mem_nonLeaves.mp (hmarked hp)).1 hchild
  have hpair : (marked : Set ℕ).PairwiseDisjoint F.children := by
    intro p hp q hq hpq
    exact F.children_pairwise_disjoint (mem_nonLeaves.mp (hmarked hp)).1
      (mem_nonLeaves.mp (hmarked hq)).1 hpq
  rw [cutVertices, Finset.card_union_of_disjoint hdis,
    Finset.card_biUnion hpair]
  have hbalance := F.sum_extra_children_add_card_roots
  omega

#print axioms sum_extra_children_add_card_roots
#print axioms extra_children_pairwise_disjoint
#print axioms roots_disjoint_extraChildren
#print axioms extraChildren_card
#print axioms chargedVertices_card
#print axioms cutVertices_card

end

end Erdos1052Forest.NatForest
