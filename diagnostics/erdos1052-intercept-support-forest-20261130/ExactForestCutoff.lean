/- SPDX-License-Identifier: Apache-2.0 -/
import ExactFiveForest
import FiniteCunninghamSegments
import ForestCharges

/-!
# Finite empty-interval transfer for the actual prime forest

This file turns finite pure-segment arithmetic into a statement about
all vertices of the actual forest arising from ExactData. No infinite
sequence, compactness argument, or unproved global cutoff is assumed.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase7.ExactForestCutoff

def pureRay (q i : ℕ) : ℕ := 2^i*(q-1)+1

@[simp] theorem pureRay_zero {q : ℕ} (hq : 1 ≤ q) : pureRay q 0 = q := by
  simp [pureRay, Nat.sub_add_cancel hq]

theorem pureRay_step (q i : ℕ) : pureRay q (i+1)+1 = 2*pureRay q i := by
  simp only [pureRay, pow_succ]
  ring

/-- A decreasing finite prime set with a pure successor at every unmarked
vertex decomposes into finite pure segments ending at a marked vertex. -/
theorem exists_marked_pure_segment {P marked : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hstep : ∀ p ∈ P, p ∉ marked → ∃ q ∈ P, p+1 = 2*q)
    {p : ℕ} (hp : p ∈ P) :
    ∃ q ∈ marked, ∃ m : ℕ,
      q ≤ p ∧ p = pureRay q m ∧ ∀ i ≤ m, pureRay q i ∈ P := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hpm : p ∈ marked
    · refine ⟨p, hpm, 0, le_rfl, ?_, ?_⟩
      · exact (pureRay_zero (hprime p hp).one_lt.le).symm
      · intro i hi
        have : i = 0 := by omega
        simpa [this, pureRay_zero (hprime p hp).one_lt.le] using hp
    · obtain ⟨q, hq, heq⟩ := hstep p hp hpm
      have hqlt : q < p := by have := (hprime q hq).two_le; omega
      obtain ⟨r, hr, m, hrq, hqr, hpath⟩ := ih q hqlt hq
      have hlast : p = pureRay r (m+1) := by
        have hs := pureRay_step r m
        rw [← hqr] at hs
        omega
      refine ⟨r, hr, m+1, hrq.trans hqlt.le, hlast, ?_⟩
      intro i hi
      by_cases him : i ≤ m
      · exact hpath i him
      · have : i = m+1 := by omega
        simpa [this, ← hlast] using hp

/-- Empty marked interval transfers to an empty interval for every prime
vertex. The upper endpoint U is arbitrary: no recurrence is assumed. -/
theorem empty_marked_interval_bounds_nodes {P marked : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2)
    (hmarked : marked ⊆ P)
    (hstep : ∀ p ∈ P, p ∉ marked → ∃ q ∈ P, p+1 = 2*q)
    {H U : ℕ} (hempty : ∀ q ∈ marked, H < q → U < q)
    {p : ℕ} (hp : p ∈ P) (hpU : p ≤ U) : p ≤ H*2^H := by
  obtain ⟨q, hq, m, hqp, heq, hpath⟩ :=
    exists_marked_pure_segment hprime hstep hp
  have hqP : q ∈ P := hmarked hq
  have hqH : q ≤ H := by
    by_contra h
    have := hempty q hq (by omega)
    omega
  have hzero : pureRay q 0 = q := pureRay_zero (hprime q hqP).one_lt.le
  have hbound := Erdos1052Phase6.FiniteCunningham.finite_prime_segment_endpoint_le
    (f := pureRay q) (m := m) (H := H)
    (fun i hi => hprime _ (hpath i hi))
    (by simpa only [hzero] using hodd q hqP)
    (fun i _ => pureRay_step q i)
    (by simpa only [hzero] using hqH)
  simpa only [← heq] using hbound

end Erdos1052Phase7.ExactForestCutoff

namespace Erdos1052Forest.NatForest

noncomputable def branchVertices (F : NatForest) : Finset ℕ :=
  F.nodes.filter (fun p => 2 ≤ (F.children p).card)

@[simp] theorem mem_branchVertices {F : NatForest} {p : ℕ} :
    p ∈ F.branchVertices ↔ p ∈ F.nodes ∧ 2 ≤ (F.children p).card := by
  simp [branchVertices]

theorem branchVertices_subset_nonLeaves (F : NatForest) :
    F.branchVertices ⊆ F.nonLeaves := by
  intro p hp
  obtain ⟨hpn, hcard⟩ := mem_branchVertices.mp hp
  refine mem_nonLeaves.mpr ⟨hpn, ?_⟩
  intro hzero
  simp [hzero] at hcard

/-- A branch consumes at least one excess child. The root correction
is retained; L-r is not a lower bound on branch-vertex count. -/
theorem card_branches_add_roots_le_leaves (F : NatForest) :
    F.branchVertices.card + F.roots.card ≤ F.leaves.card := by
  have hcount : F.branchVertices.card ≤
      ∑ p ∈ F.nonLeaves, ((F.children p).card-1) := by
    calc
      F.branchVertices.card = ∑ _ ∈ F.branchVertices, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ F.branchVertices, ((F.children p).card-1) := by
        apply Finset.sum_le_sum
        intro p hp
        have := (mem_branchVertices.mp hp).2
        omega
      _ ≤ ∑ p ∈ F.nonLeaves, ((F.children p).card-1) :=
        Finset.sum_le_sum_of_subset_of_nonneg F.branchVertices_subset_nonLeaves
          (fun _ _ _ => Nat.zero_le _)
  have := F.sum_extra_children_add_card_roots
  omega

end Erdos1052Forest.NatForest

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

/-- The complete actual prime forest, constructed directly from exact
balance. It contains both source forests without an extra coverage input. -/
noncomputable def allForest (E : ExactData a e P) : NatForest where
  nodes := P
  children := fun p => ordinaryFactors (p+1)
  children_mem := by
    intro p hp q hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
    exact E.successor_mem hp hqo hqd
  child_lt := by
    intro p q hp hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
    exact E.child_lt hp hqo hqd
  unique_parent := by
    intro p r q hp hr hqp hqr
    obtain ⟨hqo, hqpd, _⟩ := mem_ordinaryFactors.mp hqp
    obtain ⟨_, hqrd, _⟩ := mem_ordinaryFactors.mp hqr
    exact E.unique_parent hp hr hqo hqpd hqrd

@[simp] theorem allForest_nodes (E : ExactData a e P) : E.allForest.nodes = P := rfl

@[simp] theorem allForest_children (E : ExactData a e P) (p : ℕ) :
    E.allForest.children p = ordinaryFactors (p+1) := rfl

@[simp] theorem allForest_leaves (E : ExactData a e P) :
    E.allForest.leaves = E.allLeaves := rfl

def smoothMultiplier (p : ℕ) : ℕ :=
  2^((p+1).factorization 2)*5^((p+1).factorization 5)

noncomputable def internalExceptions (E : ExactData a e P) : Finset ℕ :=
  E.allForest.nonLeaves.filter (fun p => smoothMultiplier p ≠ 2)

noncomputable def Ktotal (E : ExactData a e P) : ℕ := E.internalExceptions.card

noncomputable def criticalVertices (E : ExactData a e P) : Finset ℕ :=
  E.allForest.leaves ∪ E.allForest.branchVertices ∪ E.internalExceptions

theorem criticalVertices_subset (E : ExactData a e P) : E.criticalVertices ⊆ P := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hl | hb
    · exact E.allForest.leaves_subset_nodes hl
    · exact (NatForest.mem_branchVertices.mp hb).1
  · exact (NatForest.mem_nonLeaves.mp (Finset.mem_filter.mp hp).1).1

/-- Count critical vertices from the actual leaves and the exact
internal-exception definition. No vertex-height bound is assumed. -/
theorem criticalVertices_card_le (E : ExactData a e P) :
    E.criticalVertices.card ≤ 2*E.Ltotal+E.Ktotal := by
  have hb := E.allForest.card_branches_add_roots_le_leaves
  have h1 := Finset.card_union_le (E.allForest.leaves ∪ E.allForest.branchVertices)
    E.internalExceptions
  have h2 := Finset.card_union_le E.allForest.leaves E.allForest.branchVertices
  change E.criticalVertices.card ≤ 2*E.allForest.leaves.card+E.internalExceptions.card
  unfold criticalVertices
  omega

/-- Every noncritical vertex in the actual complete forest has one
ordinary child and multiplier exactly two. -/
theorem noncritical_pure_step (E : ExactData a e P) {p : ℕ} (hp : p ∈ P)
    (hn : p ∉ E.criticalVertices) : ∃ q ∈ P, p+1 = 2*q := by
  have hnotL : p ∉ E.allForest.leaves := by
    intro h
    exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnotB : p ∉ E.allForest.branchVertices := by
    intro h
    exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnotK : p ∉ E.internalExceptions := by
    intro h
    exact hn (Finset.mem_union_right _ h)
  have hnon : p ∈ E.allForest.nonLeaves := by
    apply NatForest.mem_nonLeaves.mpr
    refine ⟨hp, ?_⟩
    intro hempty
    exact hnotL (NatForest.mem_leaves.mpr ⟨hp, hempty⟩)
  have hcard : (E.allForest.children p).card = 1 := by
    have hpos := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (NatForest.mem_nonLeaves.mp hnon).2)
    have hsmall : ¬ 2 ≤ (E.allForest.children p).card := by
      intro h
      exact hnotB (NatForest.mem_branchVertices.mpr ⟨hp, h⟩)
    omega
  have hM : smoothMultiplier p = 2 := by
    by_contra h
    exact hnotK (Finset.mem_filter.mpr ⟨hnon, h⟩)
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hqmem : q ∈ E.allForest.children p := by
    rw [hq]
    exact Finset.mem_singleton_self q
  refine ⟨q, E.allForest.children_mem hp hqmem, ?_⟩
  have heq := ordinary_factorization_split (by omega : p+1 ≠ 0)
    (fun r hr => E.ordinary_not_sq_successor hp hr)
  change p+1 = smoothMultiplier p * ∏ r ∈ E.allForest.children p, r at heq
  simpa only [hM, hq, Finset.prod_singleton] using heq

/-- The missing bridge in the explicit-cutoff proof: an empty critical
interval (H,U] forces no actual prime in (H*2^H,U]. -/
theorem empty_critical_interval_bounds_nodes (E : ExactData a e P)
    {H U p : ℕ}
    (hempty : ∀ q ∈ E.criticalVertices, H < q → U < q)
    (hp : p ∈ P) (hpU : p ≤ U) : p ≤ H*2^H :=
  Erdos1052Phase7.ExactForestCutoff.empty_marked_interval_bounds_nodes
    (fun r hr => (E.ordinary r hr).1)
    (fun r hr => (E.ordinary r hr).2.1)
    E.criticalVertices_subset
    (fun _r hr hn => E.noncritical_pure_step hr hn)
    hempty hp hpU

/-- Equality of the two finite prefixes, assuming the upper cutoff
contains the lower one. -/
theorem prime_prefix_eq_of_empty_critical_interval (E : ExactData a e P)
    {H U : ℕ} (hCU : H*2^H ≤ U)
    (hempty : ∀ q ∈ E.criticalVertices, H < q → U < q) :
    P.filter (fun p => p ≤ U) = P.filter (fun p => p ≤ H*2^H) := by
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hpU⟩
    exact ⟨hp, E.empty_critical_interval_bounds_nodes hempty hp hpU⟩
  · rintro ⟨hp, hpC⟩
    exact ⟨hp, hpC.trans hCU⟩

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Phase7.ExactForestCutoff.exists_marked_pure_segment
#print axioms Erdos1052Phase7.ExactForestCutoff.empty_marked_interval_bounds_nodes
#print axioms Erdos1052Forest.NatForest.card_branches_add_roots_le_leaves
#print axioms Erdos1052Phase3.ExactData.criticalVertices_card_le
#print axioms Erdos1052Phase3.ExactData.noncritical_pure_step
#print axioms Erdos1052Phase3.ExactData.empty_critical_interval_bounds_nodes
#print axioms Erdos1052Phase3.ExactData.prime_prefix_eq_of_empty_critical_interval
