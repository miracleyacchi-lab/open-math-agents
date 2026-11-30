/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rigidity of finite abundance products over odd primes

The integer cross-product statement implies that the positive rational
product `prod (1+1/p)` uniquely determines a finite set of odd primes.
This is a partial structural result, not the Erdős 1052 boundedness theorem.
-/

namespace Erdos1052Rigidity

open scoped BigOperators

theorem top_prime_not_dvd_successor {p q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : Odd p) (hpq : p ≤ q) :
    ¬ q ∣ p+1 := by
  intro hd
  have ht : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := hp
    omega
  have hh : q*2 ∣ p+1 :=
    Nat.Prime.dvd_mul_of_dvd_ne hq2 hq Nat.prime_two hd ht
  have hm := Nat.le_of_dvd (by omega : 0 < p+1) hh
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

private theorem top_prime_not_dvd_successor_product {S : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hmax : ∀ p ∈ S, p ≤ q) :
    ¬ q ∣ ∏ p ∈ S, (p+1) := by
  intro hd
  obtain ⟨p,hp,hdp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact top_prime_not_dvd_successor hq hq2
    ((hS p hp).1.odd_of_ne_two (hS p hp).2) (hmax p hp) hdp

private theorem top_mem_transfer {S T : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hn : ¬ q ∣ ∏ p ∈ S, (p+1))
    (balance : (∏ p ∈ S, (p+1))*(∏ p ∈ T, p) =
      (∏ p ∈ T, (p+1))*(∏ p ∈ S, p)) (hqs : q ∈ S) : q ∈ T := by
  have hd : q ∣ (∏ p ∈ T, (p+1))*(∏ p ∈ S, p) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqs) _
  rw [← balance] at hd
  have hdt : q ∣ ∏ p ∈ T, p := (hq.dvd_mul.mp hd).resolve_left hn
  obtain ⟨p,hp,hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdt
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hT p hp).1).mp hqp
  exact eq.symm ▸ hp

private theorem abundance_cross_injective_aux (N : ℕ) :
    ∀ S T : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ S ∪ T, p < N) →
    (∏ p ∈ S, (p+1))*(∏ p ∈ T, p) =
      (∏ p ∈ T, (p+1))*(∏ p ∈ S, p) → S=T := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S T hS hT hbound balance
    by_cases hu : (S ∪ T).Nonempty
    · let q := (S ∪ T).max' hu
      have hqm : q ∈ S ∪ T := Finset.max'_mem _ hu
      have hqn : q < N := hbound q hqm
      have hq : q.Prime ∧ q ≠ 2 := by
        rcases Finset.mem_union.mp hqm with hs | ht
        · exact hS q hs
        · exact hT q ht
      have hmax : ∀ p ∈ S ∪ T, p ≤ q := fun p hp => Finset.le_max' _ p hp
      have hnS := top_prime_not_dvd_successor_product hq.1 hq.2 hS
        (fun p hp => hmax p (Finset.mem_union_left _ hp))
      have hnT := top_prime_not_dvd_successor_product hq.1 hq.2 hT
        (fun p hp => hmax p (Finset.mem_union_right _ hp))
      have hboth : q ∈ S ∧ q ∈ T := by
        rcases Finset.mem_union.mp hqm with hs | ht
        · exact ⟨hs,top_mem_transfer hq.1 hT hnS balance hs⟩
        · exact ⟨top_mem_transfer hq.1 hS hnT balance.symm ht,ht⟩
      let S' := S.erase q
      let T' := T.erase q
      have erased : (∏ p ∈ S', (p+1))*(∏ p ∈ T', p) =
          (∏ p ∈ T', (p+1))*(∏ p ∈ S', p) := by
        have h := balance
        rw [← Finset.mul_prod_erase S (fun p => p+1) hboth.1,
            ← Finset.mul_prod_erase T (fun p => p) hboth.2,
            ← Finset.mul_prod_erase T (fun p => p+1) hboth.2,
            ← Finset.mul_prod_erase S (fun p => p) hboth.1] at h
        have cancel : (q*(q+1))*((∏ p ∈ S', (p+1))*(∏ p ∈ T', p)) =
            (q*(q+1))*((∏ p ∈ T', (p+1))*(∏ p ∈ S', p)) := by
          simpa only [S', T', mul_assoc, mul_left_comm, mul_comm] using h
        exact Nat.mul_left_cancel (by have := hq.1.pos; positivity) cancel
      have bound' : ∀ p ∈ S' ∪ T', p < q := by
        intro p hp
        rcases Finset.mem_union.mp hp with hs | ht
        · obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hs
          have hle := hmax p (Finset.mem_union_left _ hp)
          omega
        · obtain ⟨hne,hp⟩ := Finset.mem_erase.mp ht
          have hle := hmax p (Finset.mem_union_right _ hp)
          omega
      have equality := ih q hqn S' T'
        (fun p hp => hS p (Finset.mem_of_mem_erase hp))
        (fun p hp => hT p (Finset.mem_of_mem_erase hp)) bound' erased
      have inserted := congrArg (fun A : Finset ℕ => insert q A) equality
      simpa only [S', T', Finset.insert_erase hboth.1, Finset.insert_erase hboth.2]
        using inserted
    · have hempty : S ∪ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      have hs : S = ∅ := (Finset.union_eq_empty.mp hempty).1
      have ht : T = ∅ := (Finset.union_eq_empty.mp hempty).2
      exact hs.trans ht.symm

/-- Finite products of (p+1)/p over odd-prime sets are injective,
expressed as an exact identity of integer cross products. -/
theorem odd_prime_abundance_injective {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (balance : (∏ p ∈ S, (p+1))*(∏ p ∈ T, p) =
      (∏ p ∈ T, (p+1))*(∏ p ∈ S, p)) : S=T := by
  apply abundance_cross_injective_aux ((S ∪ T).sup id + 1) S T hS hT _ balance
  intro p hp
  have h := Finset.le_sup (f := id) hp
  change p ≤ (S ∪ T).sup id at h
  omega

/-- The exact ordinary-prime flow imposed by a balance. -/
theorem source_support_flow {U A B : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (E : U*(∏ p ∈ P, (p+1)) = 2^A*5^B*∏ p ∈ P, p)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    p ∈ P ↔ p ∣ U ∨ ∃ q ∈ P, p < q ∧ p ∣ q+1 := by
  constructor
  · intro hmem
    have hd : p ∣ 2^A*5^B*∏ q ∈ P, q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem) _
    rw [← E] at hd
    rcases hp.dvd_mul.mp hd with hroot | hsucc
    · exact Or.inl hroot
    obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hsucc
    have heven : 2 ∣ q+1 := by
      obtain ⟨k,hk⟩ := (hP q hq).1.odd_of_ne_two (hP q hq).2.1
      omega
    have hdouble : p*2 ∣ q+1 :=
      Nat.Prime.dvd_mul_of_dvd_ne hp2 hp Nat.prime_two hdq heven
    have hle := Nat.le_of_dvd (by omega : 0 < q+1) hdouble
    have hpp := hp.two_le
    exact Or.inr ⟨q,hq,by omega,hdq⟩
  · intro supplied
    have hd : p ∣ U*∏ q ∈ P, (q+1) := by
      rcases supplied with hroot | ⟨q,hq,_,hdq⟩
      · exact dvd_mul_of_dvd_left hroot _
      · exact dvd_mul_of_dvd_right
          (hdq.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hq)) _
    rw [E] at hd
    have hn2 : ¬ p ∣ 2^A := fun h => hp2
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hn5 : ¬ p ∣ 5^B := fun h => hp5
      ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
        (hp.dvd_of_dvd_pow h))
    rcases hp.dvd_mul.mp hd with hcoeff | hprod
    · exact False.elim ((hp.dvd_mul.mp hcoeff).elim hn2 hn5)
    · obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprod
      exact ((Nat.prime_dvd_prime_iff_eq hp (hP q hq).1).mp hpq).symm ▸ hq

/-- Divisibility of the complete source forces inclusion of ordinary support.
The two stopping exponents are allowed to differ independently. -/
theorem support_mono_of_complete_source_dvd {U V A B C D : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (E1 : U*(∏ p ∈ P, (p+1)) = 2^A*5^B*∏ p ∈ P, p)
    (E2 : V*(∏ p ∈ Q, (p+1)) = 2^C*5^D*∏ p ∈ Q, p)
    (hseed : U ∣ V) : P ⊆ Q := by
  intro p hp
  by_contra hnot
  let W := P \ Q
  have wn : W.Nonempty := ⟨p,Finset.mem_sdiff.mpr ⟨hp,hnot⟩⟩
  let q := W.max' wn
  have hqw : q ∈ W := Finset.max'_mem _ wn
  obtain ⟨hqp,hqn⟩ := Finset.mem_sdiff.mp hqw
  obtain ⟨hq,hq2,hq5⟩ := hP q hqp
  have lower := (source_support_flow hP E1 hq hq2 hq5).mp hqp
  have upper := source_support_flow hQ E2 hq hq2 hq5
  apply hqn
  rcases lower with hroot | ⟨r,hr,hqr,hdiv⟩
  · exact upper.mpr (Or.inl (hroot.trans hseed))
  · have hrQ : r ∈ Q := by
      by_contra hrn
      have hrw : r ∈ W := Finset.mem_sdiff.mpr ⟨hr,hrn⟩
      have hm : r ≤ q := Finset.le_max' _ _ hrw
      omega
    exact upper.mpr (Or.inr ⟨r,hrQ,hqr,hdiv⟩)

/-- The fixed-five-exponent interface used by the exact neutral-extension bridge. -/
theorem support_mono_of_seed_dvd {a b e : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (E1 : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (E2 : (2^b+1)*(5^e+1)*(∏ p ∈ Q, (p+1)) =
      2^(b+1)*5^e*∏ p ∈ Q, p)
    (hseed : 2^a+1 ∣ 2^b+1) : P ⊆ Q := by
  apply support_mono_of_complete_source_dvd hP hQ E1 E2
  obtain ⟨k,hk⟩ := hseed
  exact ⟨k,by rw [hk]; ring⟩

#print axioms top_prime_not_dvd_successor
#print axioms odd_prime_abundance_injective
#print axioms source_support_flow
#print axioms support_mono_of_complete_source_dvd
#print axioms support_mono_of_seed_dvd

end Erdos1052Rigidity
