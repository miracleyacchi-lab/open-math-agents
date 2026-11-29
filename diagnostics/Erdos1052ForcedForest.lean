import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Forced source forests
Research-only lemmas: the entire simple prime support is forced by the
prime factors of the two external sources and closure under p+1.
No uniform bound on a is proved here. Pinned kernel check pending.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace ForcedForest

theorem odd_prime_predecessor_lt {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hd : q ∣ p+1) : q < p := by
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra h
    have h01 : k = 0 ∨ k = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at hk
    · simp only [mul_one] at hk
      obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
      obtain ⟨v, hv⟩ := hq.odd_of_ne_two hq2
      omega
  have h := Nat.mul_le_mul_left q hk2
  rw [← hk] at h
  have := hq.two_le
  omega

theorem support_has_source_or_larger_predecessor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {q : ℕ} (hqP : q ∈ P) :
    q ∣ 2^a+1 ∨ q ∣ 1+5^e ∨ ∃ p ∈ P, q < p ∧ q ∣ p+1 := by
  obtain ⟨hq, hq2⟩ := hP q hqP
  have hd : q ∣ 2^(a+1)*5^e*∏ p ∈ P, p :=
    (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left _
  rw [← E] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    exact Or.inr (Or.inr ⟨p, hp,
      odd_prime_predecessor_lt (hP p hp).1 hq (hP p hp).2 hq2 hqp, hqp⟩)

theorem support_subset_of_closed
    {a e : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hroot : ∀ q ∈ P, (q ∣ 2^a+1 ∨ q ∣ 1+5^e) → q ∈ Q)
    (hclosed : ∀ p ∈ Q, ∀ q ∈ P, q ∣ p+1 → q ∈ Q) :
    P ⊆ Q := by
  intro q hq
  by_contra hnq
  let S := P \ Q
  have hS : S.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hnq⟩⟩
  let m := S.max' hS
  have hm : m ∈ S := Finset.max'_mem S hS
  obtain ⟨hmP, hmQ⟩ := Finset.mem_sdiff.mp hm
  rcases support_has_source_or_larger_predecessor hP E hmP with h | h | ⟨p, hp, hlt, hd⟩
  · exact hmQ (hroot m hmP (Or.inl h))
  · exact hmQ (hroot m hmP (Or.inr h))
  · by_cases hpQ : p ∈ Q
    · exact hmQ (hclosed p hpQ m hmP hd)
    · have hpS : p ∈ S := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
      exact (not_lt_of_ge (Finset.le_max' S p hpS)) hlt

/-- Fixed (a,e) determine at most one genuine squarefree simple support. -/
theorem support_unique_of_balance
    {a e : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (EP : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (EQ : (2^a+1)*(1+5^e)*(∏ p ∈ Q, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ Q, p) :
    P = Q := by
  have subset_aux {X Y : Finset ℕ}
      (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
      (hY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
      (EX : (2^a+1)*(1+5^e)*(∏ p ∈ X, (p+1)) =
        2^(a+1)*5^e*∏ p ∈ X, p)
      (EY : (2^a+1)*(1+5^e)*(∏ p ∈ Y, (p+1)) =
        2^(a+1)*5^e*∏ p ∈ Y, p) : X ⊆ Y := by
    apply support_subset_of_closed (fun p hp => ⟨(hX p hp).1, (hX p hp).2.1⟩) EX
    · intro q hq hd
      have hd' : q ∣ (2^a+1)*(1+5^e)*(∏ p ∈ Y, (p+1)) := by
        rcases hd with h | h
        · exact (h.mul_right _).mul_right _
        · exact (h.mul_left _).mul_right _
      exact (FiveSupport.simple_prime (fun p hp => (hY p hp).1)
        (hX q hq).1 (hX q hq).2.1 (hX q hq).2.2
        (G := 1) (by simpa only [mul_one] using EY) hd').1
    · intro p hp q hq hd
      have hd' : q ∣ (2^a+1)*(1+5^e)*(∏ p ∈ Y, (p+1)) :=
        (hd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hp)).mul_left _
      exact (FiveSupport.simple_prime (fun p hp => (hY p hp).1)
        (hX q hq).1 (hX q hq).2.1 (hX q hq).2.2
        (G := 1) (by simpa only [mul_one] using EY) hd').1
  exact Finset.Subset.antisymm (subset_aux hP hQ EP EQ) (subset_aux hQ hP EQ EP)

#print axioms odd_prime_predecessor_lt
#print axioms support_has_source_or_larger_predecessor
#print axioms support_subset_of_closed
#print axioms support_unique_of_balance

end ForcedForest
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
