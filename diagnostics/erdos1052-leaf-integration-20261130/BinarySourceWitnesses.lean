/- SPDX-License-Identifier: Apache-2.0 -/
import TwoLeafClassification

/-!
# Explicit complete source forests for the four admissible small exponents

These are actual finite successor forests. Together with the universal
forward theorem they give an existence classification, stated explicitly
with an existential forest quantifier.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3
namespace BinarySource

def witnessOne : BinarySource 1 where
  nodes := {3}
  children := fun _ => ∅
  children_mem := by intro p hp; simp
  child_lt := by intro p q hp hq; simp at hq
  unique_parent := by intro p p' q hp hp' hq hq'; simp at hq
  prime := by intro p hp; simp only [Finset.mem_singleton] at hp; subst p; decide
  ne_two := by intro p hp; simp only [Finset.mem_singleton] at hp; omega
  ne_five := by intro p hp; simp only [Finset.mem_singleton] at hp; omega
  c := 0
  source_eq := by norm_num [NatForest.roots]
  h := fun _ => 2
  t := fun _ => 0
  hpos := by intro p hp; decide
  node_eq := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst p
    norm_num

def witnessTwo : BinarySource 2 where
  nodes := ∅
  children := fun _ => ∅
  children_mem := by intro p hp; simp
  child_lt := by intro p q hp hq; simp at hp
  unique_parent := by intro p p' q hp hp' hq hq'; simp at hp
  prime := by intro p hp; simp at hp
  ne_two := by intro p hp; simp at hp
  ne_five := by intro p hp; simp at hp
  c := 1
  source_eq := by norm_num [NatForest.roots]
  h := fun _ => 1
  t := fun _ => 0
  hpos := by intro p hp; decide
  node_eq := by intro p hp; simp at hp

def witnessSix : BinarySource 6 where
  nodes := {13, 7}
  children := fun p => if p = 13 then {7} else ∅
  children_mem := by
    intro p hp q hq
    by_cases h13 : p = 13
    · subst p
      simp only [if_true, Finset.mem_singleton] at hq
      subst q
      simp
    · simp [h13] at hq
  child_lt := by
    intro p q hp hq
    by_cases h13 : p = 13
    · subst p
      simp only [if_true, Finset.mem_singleton] at hq
      omega
    · simp [h13] at hq
  unique_parent := by
    intro p p' q hp hp' hq hq'
    by_cases h13 : p = 13
    · by_cases h13' : p' = 13
      · omega
      · simp [h13'] at hq'
    · simp [h13] at hq
  prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  ne_two := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  ne_five := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  c := 1
  source_eq := by norm_num [NatForest.roots, Finset.filter_insert, Finset.filter_singleton]
  h := fun p => if p = 7 then 3 else 1
  t := fun _ => 0
  hpos := by
    intro p hp
    split <;> decide
  node_eq := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num

def witnessTen : BinarySource 10 where
  nodes := {41, 3, 7}
  children := fun p => if p = 41 then {3, 7} else ∅
  children_mem := by
    intro p hp q hq
    by_cases h41 : p = 41
    · subst p
      simp only [if_true, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    · simp [h41] at hq
  child_lt := by
    intro p q hp hq
    by_cases h41 : p = 41
    · subst p
      simp only [if_true, Finset.mem_insert, Finset.mem_singleton] at hq
      omega
    · simp [h41] at hq
  unique_parent := by
    intro p p' q hp hp' hq hq'
    by_cases h41 : p = 41
    · by_cases h41' : p' = 41
      · omega
      · simp [h41'] at hq'
    · simp [h41] at hq
  prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  ne_two := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  ne_five := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  c := 2
  source_eq := by norm_num [NatForest.roots, Finset.filter_insert, Finset.filter_singleton]
  h := fun p => if p = 3 then 2 else if p = 7 then 3 else 1
  t := fun _ => 0
  hpos := by
    intro p hp
    split
    · decide
    · split <;> decide
  node_eq := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num

theorem witnessOne_leaves : witnessOne.leaves = {3} := by
  ext p
  simp [leaves, NatForest.leaves, witnessOne]

theorem witnessTwo_leaves : witnessTwo.leaves = ∅ := by
  ext p
  simp [leaves, NatForest.leaves, witnessTwo]

theorem witnessSix_leaves : witnessSix.leaves = {7} := by
  ext p
  simp [leaves, NatForest.leaves, witnessSix]
  omega

theorem witnessTen_leaves : witnessTen.leaves = {3, 7} := by
  ext p
  simp [leaves, NatForest.leaves, witnessTen]
  omega

/-- Exactly these positive exponents admit a complete binary source forest
with at most two leaves. This is an existence equivalence. -/
theorem exists_two_leaf_source_iff {a : ℕ} (ha : 0 < a) :
    (∃ F : BinarySource a, F.leaves.card ≤ 2) ↔
      a = 1 ∨ a = 2 ∨ a = 6 ∨ a = 10 := by
  constructor
  · rintro ⟨F, hF⟩
    exact F.two_leaf_classification ha hF
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨witnessOne, by rw [witnessOne_leaves]; decide⟩
    · exact ⟨witnessTwo, by rw [witnessTwo_leaves]; decide⟩
    · exact ⟨witnessSix, by rw [witnessSix_leaves]; decide⟩
    · exact ⟨witnessTen, by rw [witnessTen_leaves]; decide⟩

#print axioms exists_two_leaf_source_iff

end BinarySource
end Erdos1052Phase3
