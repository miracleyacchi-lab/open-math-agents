/- SPDX-License-Identifier: Apache-2.0 -/
import H2BinaryLeaves

/-!
# The actual five-source forest and a five-leaf lower bound

All ordinary factors of the five-source and of reached successors are
included. The two source forests are proved disjoint from unique supply.
The final count is the cardinality of actual leaves in the full prime set.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3

inductive FiveReach (e : ℕ) : ℕ → Prop where
  | source {q : ℕ} (hq : Ordinary q) (hd : q ∣ 5^e+1) : FiveReach e q
  | successor {p q : ℕ} (hp : FiveReach e p) (hq : Ordinary q)
      (hd : q ∣ p+1) : FiveReach e q

theorem FiveReach.ordinary {e q : ℕ} (h : FiveReach e q) : Ordinary q := by
  cases h with
  | source hq _ => exact hq
  | successor _ hq _ => exact hq

namespace ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem fiveReach_mem (E : ExactData a e P) {q : ℕ} (hq : FiveReach e q) : q ∈ P := by
  induction hq with
  | source hq hd => exact E.five_source_mem hq hd
  | successor _ hq hd ih => exact E.successor_mem ih hq hd

noncomputable def D5 (_E : ExactData a e P) : Finset ℕ := by
  classical
  exact P.filter (FiveReach e)

@[simp] theorem mem_D5 (E : ExactData a e P) {q : ℕ} :
    q ∈ E.D5 ↔ q ∈ P ∧ FiveReach e q := by
  classical
  simp [D5]

theorem mem_D5_iff_reach (E : ExactData a e P) {q : ℕ} :
    q ∈ E.D5 ↔ FiveReach e q := by
  rw [mem_D5]
  exact ⟨fun h => h.2, fun h => ⟨E.fiveReach_mem h, h⟩⟩

theorem D5_subset (E : ExactData a e P) : E.D5 ⊆ P := by
  intro q hq
  exact (E.mem_D5.mp hq).1

theorem ordinaryFactors_successor_subset_D5 (E : ExactData a e P) {p : ℕ}
    (hp : p ∈ E.D5) : ordinaryFactors (p+1) ⊆ E.D5 := by
  intro q hq
  obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
  exact E.mem_D5_iff_reach.mpr
    (FiveReach.successor (E.mem_D5_iff_reach.mp hp) hqo hqd)

noncomputable def fiveForest (E : ExactData a e P) : NatForest where
  nodes := E.D5
  children := fun p => ordinaryFactors (p+1)
  children_mem := E.ordinaryFactors_successor_subset_D5
  child_lt := by
    intro p q hp hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
    exact E.child_lt (E.D5_subset hp) hqo hqd
  unique_parent := by
    intro p r q hp hr hqp hqr
    obtain ⟨hqo, hqpd, _⟩ := mem_ordinaryFactors.mp hqp
    obtain ⟨_, hqrd, _⟩ := mem_ordinaryFactors.mp hqr
    exact E.unique_parent (E.D5_subset hp) (E.D5_subset hr) hqo hqpd hqrd

@[simp] theorem fiveForest_nodes (E : ExactData a e P) :
    E.fiveForest.nodes = E.D5 := rfl

@[simp] theorem fiveForest_children (E : ExactData a e P) (p : ℕ) :
    E.fiveForest.children p = ordinaryFactors (p+1) := rfl

theorem fiveForest_roots (E : ExactData a e P) :
    E.fiveForest.roots = ordinaryFactors (5^e+1) := by
  classical
  ext q
  constructor
  · intro hqr
    obtain ⟨hqn, hparents⟩ := NatForest.mem_roots.mp hqr
    have hreach := E.mem_D5_iff_reach.mp hqn
    cases hreach with
    | source hqo hqd =>
      exact mem_ordinaryFactors.mpr ⟨hqo, hqd, Nat.succ_ne_zero _⟩
    | @successor p _ hpr hqo hqd =>
      have hpn : p ∈ E.fiveForest.nodes := E.mem_D5_iff_reach.mpr hpr
      have hqc : q ∈ E.fiveForest.children p :=
        mem_ordinaryFactors.mpr ⟨hqo, hqd, by omega⟩
      exact False.elim (hparents p hpn hqc)
  · intro hq
    obtain ⟨hqo, hqd, _⟩ := mem_ordinaryFactors.mp hq
    apply NatForest.mem_roots.mpr
    refine ⟨E.mem_D5_iff_reach.mpr (FiveReach.source hqo hqd), ?_⟩
    intro p hp hqp
    exact E.five_source_not_successor (E.D5_subset hp) hqo hqd
      (mem_ordinaryFactors.mp hqp).2.1

theorem five_source_factorization_five_eq_zero (e : ℕ) :
    (5^e+1).factorization 5 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  cases e with
  | zero => norm_num at hd
  | succ e =>
    have h := Nat.dvd_iff_mod_eq_zero.mp hd
    norm_num [pow_succ, Nat.add_mod, Nat.mul_mod] at h

theorem ordinary_not_sq_five_source (E : ExactData a e P) {q : ℕ}
    (hq : Ordinary q) : ¬ q^2 ∣ 5^e+1 :=
  fun h => E.not_sq_dvd_left hq (h.trans E.fiveSource_dvd_left)

theorem five_source_factorization (E : ExactData a e P) :
    5^e+1 = 2 * ∏ q ∈ E.fiveForest.roots, q := by
  rw [E.fiveForest_roots]
  have h := ordinary_factorization_split (Nat.succ_ne_zero (5^e))
    (fun q hq => E.ordinary_not_sq_five_source hq)
  simpa [five_source_factorization_two e, five_source_factorization_five_eq_zero e] using h

noncomputable def fiveLeaves (E : ExactData a e P) : Finset ℕ := E.fiveForest.leaves

noncomputable def L5 (E : ExactData a e P) : ℕ := E.fiveLeaves.card

@[simp] theorem mem_fiveLeaves (E : ExactData a e P) {p : ℕ} :
    p ∈ E.fiveLeaves ↔ p ∈ E.D5 ∧ ordinaryFactors (p+1) = ∅ := by
  exact NatForest.mem_leaves

theorem five_root_of_prime_divisor (E : ExactData a e P) {q : ℕ}
    (hq : Ordinary q) (hd : q ∣ 5^e+1) : q ∈ E.fiveForest.roots := by
  rw [E.fiveForest_roots]
  exact mem_ordinaryFactors.mpr ⟨hq, hd, Nat.succ_ne_zero _⟩

theorem five_exponent_eq_of_single_root (E : ExactData a e P) {q d : ℕ}
    (hroots : E.fiveForest.roots = {q}) (hqd : 2*q = 5^d+1) : e = d := by
  have hs := E.five_source_factorization
  rw [hroots, Finset.prod_singleton] at hs
  have hpow : 5^e = 5^d := by omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 5) hpow

theorem five_exponent_small_of_leaves_le_one (E : ExactData a e P)
    (h8 : ¬ 8 ∣ e) (hL : E.L5 ≤ 1) : e = 1 ∨ e = 2 ∨ e = 4 := by
  classical
  have hc : E.fiveForest.roots.card ≤ 1 :=
    E.fiveForest.card_roots_le_card_leaves.trans hL
  have hsingle {q : ℕ} (hq : q ∈ E.fiveForest.roots) :
      E.fiveForest.roots = {q} := by
    ext p
    constructor
    · intro hp
      exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hc) p hp q hq)
    · intro hp
      have he := Finset.mem_singleton.mp hp
      simpa [he] using hq
  rcases exponent_cases h8 with ho | ht | hf
  · have hr : 3 ∈ E.fiveForest.roots := E.five_root_of_prime_divisor
      (by norm_num [Ordinary])
      (five_source_divisor_of_residue (d := 1) ho (by norm_num))
    exact Or.inl (E.five_exponent_eq_of_single_root (hsingle hr) (by norm_num))
  · have hr : 13 ∈ E.fiveForest.roots := E.five_root_of_prime_divisor
      (by norm_num [Ordinary])
      (five_source_divisor_of_residue (d := 2) ht (by norm_num))
    exact Or.inr (Or.inl (E.five_exponent_eq_of_single_root (hsingle hr) (by norm_num)))
  · have hr : 313 ∈ E.fiveForest.roots := E.five_root_of_prime_divisor
      (by norm_num [Ordinary])
      (five_source_divisor_of_residue (d := 4) hf (by norm_num))
    exact Or.inr (Or.inr (E.five_exponent_eq_of_single_root (hsingle hr) (by norm_num)))

/-- Under `8 ∤ e`, every exact solution with `e ≥ 5` has at least two
leaves in its actual five-source component. -/
theorem two_le_five_leaves (E : ExactData a e P) (he : 5 ≤ e)
    (h8 : ¬ 8 ∣ e) : 2 ≤ E.L5 := by
  by_contra h
  have hs := E.five_exponent_small_of_leaves_le_one h8 (by omega)
  omega

theorem sourceReach_not_fiveReach (E : ExactData a e P) {q : ℕ}
    (hq : SourceReach a q) : ¬ FiveReach e q := by
  induction hq with
  | source hqo hqd =>
    intro hf
    cases hf with
    | source _ hfd => exact E.sources_disjoint hqo hqd hfd
    | successor hpr _ hfd =>
      exact E.source_not_successor (E.fiveReach_mem hpr) hqo hqd hfd
  | @successor p q hpr hqo hqd ih =>
    intro hf
    cases hf with
    | source _ hfd =>
      exact E.five_source_not_successor (E.sourceReach_mem hpr) hqo hfd hqd
    | @successor r _ hfr _ hfd =>
      have heq := E.unique_parent (E.sourceReach_mem hpr) (E.fiveReach_mem hfr)
        hqo hqd hfd
      subst r
      exact ih hfr

theorem disjoint_D2_D5 (E : ExactData a e P) : Disjoint E.D2 E.D5 := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hq2 hq5
  exact E.sourceReach_not_fiveReach (E.mem_D2_iff_reach.mp hq2)
    (E.mem_D5_iff_reach.mp hq5)

/-- Every ordinary prime in the solution is supplied either by one of the
two sources or by the successor of another member of the prime set. -/
theorem source_or_parent (E : ExactData a e P) {q : ℕ} (hq : q ∈ P) :
    q ∣ 2^a+1 ∨ q ∣ 5^e+1 ∨ ∃ p ∈ P, q ∣ p+1 := by
  have hqp := (E.ordinary q hq).1
  have hd : q ∣ E.leftSide := by
    change q ∣ (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1))
    rw [E.balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
  rcases hqp.dvd_mul.mp hd with hs | hn
  · rcases hqp.dvd_mul.mp hs with h2 | h5
    · exact Or.inl h2
    · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr ((Prime.dvd_finsetProd_iff hqp.prime _).mp hn))

/-- Completeness of the two source components: an omitted prime maximal
among omitted primes would need a strictly larger omitted parent. -/
theorem D2_union_D5 (E : ExactData a e P) : E.D2 ∪ E.D5 = P := by
  classical
  apply Finset.Subset.antisymm (Finset.union_subset E.D2_subset E.D5_subset)
  intro q hq
  by_contra hmissing
  let M := P \ (E.D2 ∪ E.D5)
  have hM : M.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hmissing⟩⟩
  let r := M.max' hM
  have hrM : r ∈ M := Finset.max'_mem M hM
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hrM).1
  have hrmissing : r ∉ E.D2 ∪ E.D5 := (Finset.mem_sdiff.mp hrM).2
  have hro := E.ordinary r hrP
  rcases E.source_or_parent hrP with h2 | h5 | ⟨p, hp, hrd⟩
  · exact hrmissing (Finset.mem_union.mpr (Or.inl
      (E.mem_D2_iff_reach.mpr (SourceReach.source hro h2))))
  · exact hrmissing (Finset.mem_union.mpr (Or.inr
      (E.mem_D5_iff_reach.mpr (FiveReach.source hro h5))))
  · have hpoutside : p ∉ E.D2 ∪ E.D5 := by
      intro hpin
      rcases Finset.mem_union.mp hpin with hp2 | hp5
      · exact hrmissing (Finset.mem_union.mpr (Or.inl
          (E.mem_D2_iff_reach.mpr
            (SourceReach.successor (E.mem_D2_iff_reach.mp hp2) hro hrd))))
      · exact hrmissing (Finset.mem_union.mpr (Or.inr
          (E.mem_D5_iff_reach.mpr
            (FiveReach.successor (E.mem_D5_iff_reach.mp hp5) hro hrd))))
    have hpM : p ∈ M := Finset.mem_sdiff.mpr ⟨hp, hpoutside⟩
    have hpmax : p ≤ r := Finset.le_max' M p hpM
    have hplt : r < p := E.child_lt hp hro hrd
    omega

noncomputable def allLeaves (_E : ExactData a e P) : Finset ℕ := by
  classical
  exact P.filter (fun p => ordinaryFactors (p+1) = ∅)

noncomputable def Ltotal (E : ExactData a e P) : ℕ := E.allLeaves.card

@[simp] theorem mem_allLeaves (E : ExactData a e P) {p : ℕ} :
    p ∈ E.allLeaves ↔ p ∈ P ∧ ordinaryFactors (p+1) = ∅ := by
  classical
  simp [allLeaves]

theorem binaryLeaves_subset_allLeaves (E : ExactData a e P) :
    E.binaryLeaves ⊆ E.allLeaves := by
  intro p hp
  obtain ⟨hpn, hpc⟩ := E.mem_binaryLeaves.mp hp
  exact E.mem_allLeaves.mpr ⟨E.D2_subset hpn, hpc⟩

theorem fiveLeaves_subset_allLeaves (E : ExactData a e P) :
    E.fiveLeaves ⊆ E.allLeaves := by
  intro p hp
  obtain ⟨hpn, hpc⟩ := E.mem_fiveLeaves.mp hp
  exact E.mem_allLeaves.mpr ⟨E.D5_subset hpn, hpc⟩

theorem disjoint_binaryLeaves_fiveLeaves (E : ExactData a e P) :
    Disjoint E.binaryLeaves E.fiveLeaves := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hq2 hq5
  exact Finset.disjoint_left.mp E.disjoint_D2_D5
    (E.mem_binaryLeaves.mp hq2).1 (E.mem_fiveLeaves.mp hq5).1

theorem allLeaves_eq_binary_union_five (E : ExactData a e P) :
    E.allLeaves = E.binaryLeaves ∪ E.fiveLeaves := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hpn, hpc⟩ := E.mem_allLeaves.mp hp
    rw [← E.D2_union_D5] at hpn
    rcases Finset.mem_union.mp hpn with hp2 | hp5
    · exact Finset.mem_union.mpr (Or.inl (E.mem_binaryLeaves.mpr ⟨hp2, hpc⟩))
    · exact Finset.mem_union.mpr (Or.inr (E.mem_fiveLeaves.mpr ⟨hp5, hpc⟩))
  · intro hp
    rcases Finset.mem_union.mp hp with hp2 | hp5
    · exact E.binaryLeaves_subset_allLeaves hp2
    · exact E.fiveLeaves_subset_allLeaves hp5

theorem total_leaves_eq_binary_add_five (E : ExactData a e P) :
    E.Ltotal = E.L2 + E.L5 := by
  change E.allLeaves.card = E.binaryLeaves.card + E.fiveLeaves.card
  rw [E.allLeaves_eq_binary_union_five]
  exact Finset.card_union_of_disjoint E.disjoint_binaryLeaves_fiveLeaves

theorem binary_add_five_le_total_leaves (E : ExactData a e P) :
    E.L2 + E.L5 ≤ E.Ltotal := by
  classical
  change E.binaryLeaves.card + E.fiveLeaves.card ≤ E.allLeaves.card
  rw [← Finset.card_union_of_disjoint E.disjoint_binaryLeaves_fiveLeaves]
  apply Finset.card_le_card
  exact Finset.union_subset E.binaryLeaves_subset_allLeaves E.fiveLeaves_subset_allLeaves

/-- Every exact solution with positive binary exponent, `e ≥ 5`, and
`8 ∤ e` has at least five actual ordinary leaves in its full prime set. -/
theorem five_le_total_leaves (E : ExactData a e P) (ha : 0 < a)
    (he : 5 ≤ e) (h8 : ¬ 8 ∣ e) : 5 ≤ E.Ltotal := by
  have h2 := E.three_le_binary_leaves ha (by omega) h8
  have h5 := E.two_le_five_leaves he h8
  have hsum := E.binary_add_five_le_total_leaves
  omega

theorem H2_five_le_total_leaves (E : ExactData a e P) (ha : 0 < a)
    (he : 41 ≤ e) (h8 : ¬ 8 ∣ e) : 5 ≤ E.Ltotal :=
  E.five_le_total_leaves ha (by omega) h8

#print axioms fiveForest_roots
#print axioms two_le_five_leaves
#print axioms disjoint_D2_D5
#print axioms D2_union_D5
#print axioms total_leaves_eq_binary_add_five
#print axioms five_le_total_leaves
#print axioms H2_five_le_total_leaves

end ExactData
end Erdos1052Phase3
