/- SPDX-License-Identifier: Apache-2.0 -/
import BalanceCore
import TwoLeafClassification

/-!
# The actual binary forest of an exact balance solution

Reachability starts at every ordinary prime divisor of `2^a+1` and follows
every ordinary prime divisor of each reached vertex's successor. Exact
balance proves closure inside the given finite prime set, unique supply,
strict descent, and ordinary squarefreeness. These facts construct the
`BinarySource` object used by the source classification theorem.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3

inductive SourceReach (a : ℕ) : ℕ → Prop where
  | source {q : ℕ} (hq : Ordinary q) (hd : q ∣ 2^a+1) : SourceReach a q
  | successor {p q : ℕ} (hp : SourceReach a p) (hq : Ordinary q)
      (hd : q ∣ p+1) : SourceReach a q

theorem SourceReach.ordinary {a q : ℕ} (h : SourceReach a q) : Ordinary q := by
  cases h with
  | source hq _ => exact hq
  | successor _ hq _ => exact hq

namespace ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem sourceReach_mem (E : ExactData a e P) {q : ℕ} (hq : SourceReach a q) :
    q ∈ P := by
  induction hq with
  | source hq hd => exact E.source_mem hq hd
  | successor _ hq hd ih => exact E.successor_mem ih hq hd

noncomputable def D2 (_E : ExactData a e P) : Finset ℕ := by
  classical
  exact P.filter (SourceReach a)

@[simp] theorem mem_D2 (E : ExactData a e P) {q : ℕ} :
    q ∈ E.D2 ↔ q ∈ P ∧ SourceReach a q := by
  classical
  simp [D2]

theorem mem_D2_iff_reach (E : ExactData a e P) {q : ℕ} :
    q ∈ E.D2 ↔ SourceReach a q := by
  rw [mem_D2]
  exact ⟨fun h => h.2, fun h => ⟨E.sourceReach_mem h, h⟩⟩

theorem D2_subset (E : ExactData a e P) : E.D2 ⊆ P := by
  intro q hq
  exact (E.mem_D2.mp hq).1

theorem ordinaryFactors_successor_subset_D2 (E : ExactData a e P) {p : ℕ}
    (hp : p ∈ E.D2) : ordinaryFactors (p+1) ⊆ E.D2 := by
  intro q hq
  obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
  exact E.mem_D2_iff_reach.mpr
    (SourceReach.successor (E.mem_D2_iff_reach.mp hp) hqo hqd)

noncomputable def binaryForest (E : ExactData a e P) : NatForest where
  nodes := E.D2
  children := fun p => ordinaryFactors (p+1)
  children_mem := E.ordinaryFactors_successor_subset_D2
  child_lt := by
    intro p q hp hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
    exact E.child_lt (E.D2_subset hp) hqo hqd
  unique_parent := by
    intro p r q hp hr hqp hqr
    obtain ⟨hqo, hqpd, _⟩ := mem_ordinaryFactors.mp hqp
    obtain ⟨_, hqrd, _⟩ := mem_ordinaryFactors.mp hqr
    exact E.unique_parent (E.D2_subset hp) (E.D2_subset hr) hqo hqpd hqrd

@[simp] theorem binaryForest_nodes (E : ExactData a e P) :
    E.binaryForest.nodes = E.D2 := rfl

@[simp] theorem binaryForest_children (E : ExactData a e P) (p : ℕ) :
    E.binaryForest.children p = ordinaryFactors (p+1) := rfl

theorem binaryForest_roots (E : ExactData a e P) :
    E.binaryForest.roots = ordinaryFactors (2^a+1) := by
  classical
  ext q
  constructor
  · intro hqr
    obtain ⟨hqn, hparents⟩ := NatForest.mem_roots.mp hqr
    have hreach := E.mem_D2_iff_reach.mp hqn
    cases hreach with
    | source hqo hqd =>
      exact mem_ordinaryFactors.mpr ⟨hqo, hqd, Nat.succ_ne_zero _⟩
    | @successor p _ hpr hqo hqd =>
      have hpn : p ∈ E.binaryForest.nodes := E.mem_D2_iff_reach.mpr hpr
      have hqc : q ∈ E.binaryForest.children p :=
        mem_ordinaryFactors.mpr ⟨hqo, hqd, by omega⟩
      exact False.elim (hparents p hpn hqc)
  · intro hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
    apply NatForest.mem_roots.mpr
    refine ⟨E.mem_D2_iff_reach.mpr (SourceReach.source hqo hqd), ?_⟩
    intro p hp hqp
    exact E.source_not_successor (E.D2_subset hp) hqo hqd
      (mem_ordinaryFactors.mp hqp).2.1

theorem source_factorization_two_eq_zero (ha : 0 < a) :
    (2^a+1).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  intro hd
  have hz := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [hk, pow_succ] at hz
  norm_num [Nat.add_mod, Nat.mul_mod] at hz

theorem successor_factorization_two_pos (E : ExactData a e P) {p : ℕ}
    (hp : p ∈ P) : 0 < (p+1).factorization 2 := by
  have ho := (E.ordinary p hp).1.odd_of_ne_two (E.ordinary p hp).2.1
  have hd : 2 ∣ p+1 := even_iff_two_dvd.mp ho.add_one
  have hle := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1 ≠ 0)).mp hd
  omega

noncomputable def binarySource (E : ExactData a e P) (ha : 0 < a) : BinarySource a where
  toNatForest := E.binaryForest
  prime := fun p hp => (E.ordinary p (E.D2_subset hp)).1
  ne_two := fun p hp => (E.ordinary p (E.D2_subset hp)).2.1
  ne_five := fun p hp => (E.ordinary p (E.D2_subset hp)).2.2
  c := (2^a+1).factorization 5
  source_eq := by
    rw [E.binaryForest_roots]
    have h := ordinary_factorization_split (Nat.succ_ne_zero (2^a))
      (fun q hq => E.ordinary_not_sq_source hq)
    simpa [source_factorization_two_eq_zero ha] using h
  h := fun p => (p+1).factorization 2
  t := fun p => (p+1).factorization 5
  hpos := fun p hp => E.successor_factorization_two_pos (E.D2_subset hp)
  node_eq := by
    intro p hp
    exact ordinary_factorization_split (by omega : p+1 ≠ 0)
      (fun q hq => E.ordinary_not_sq_successor (E.D2_subset hp) hq)

@[simp] theorem binarySource_toNatForest (E : ExactData a e P) (ha : 0 < a) :
    (E.binarySource ha).toNatForest = E.binaryForest := rfl

@[simp] theorem binarySource_nodes (E : ExactData a e P) (ha : 0 < a) :
    (E.binarySource ha).nodes = E.D2 := rfl

@[simp] theorem binarySource_children (E : ExactData a e P) (ha : 0 < a) (p : ℕ) :
    (E.binarySource ha).children p = ordinaryFactors (p+1) := rfl

theorem binarySource_roots (E : ExactData a e P) (ha : 0 < a) :
    (E.binarySource ha).roots = ordinaryFactors (2^a+1) := E.binaryForest_roots

noncomputable def binaryLeaves (E : ExactData a e P) : Finset ℕ := E.binaryForest.leaves

noncomputable def L2 (E : ExactData a e P) : ℕ := E.binaryLeaves.card

@[simp] theorem mem_binaryLeaves (E : ExactData a e P) {p : ℕ} :
    p ∈ E.binaryLeaves ↔ p ∈ E.D2 ∧ ordinaryFactors (p+1) = ∅ := by
  exact NatForest.mem_leaves

@[simp] theorem binarySource_leaves (E : ExactData a e P) (ha : 0 < a) :
    (E.binarySource ha).leaves = E.binaryLeaves := rfl

/-- The source classification applies to the actual binary component of
every exact-balance solution, without additional graph hypotheses. -/
theorem two_leaf_classification (E : ExactData a e P) (ha : 0 < a)
    (hL : E.L2 ≤ 2) : a = 1 ∨ a = 2 ∨ a = 6 ∨ a = 10 :=
  (E.binarySource ha).two_leaf_classification ha hL

end ExactData
end Erdos1052Phase3
