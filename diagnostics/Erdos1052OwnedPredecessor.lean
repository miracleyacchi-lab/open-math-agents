import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
Arithmetic consequences of the owned-predecessor bound.
The global disjunction and the 33-prime membership premise are
not yet formalized. This is NOT a proof of the official H2.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.OwnedPredecessor

theorem no_shared_odd_prime_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p r q : ℕ} (hp : p ∈ P) (hr : r ∈ P)
    (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) : False := by
  have hrErase : r ∈ P.erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩
  have hqErase : q ∣ ∏ x ∈ P.erase p, (x+1) :=
    hqr.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hrErase)
  have hqSq : q^2 ∣ ∏ x ∈ P, (x+1) := by
    rw [← Finset.mul_prod_erase P (fun x : ℕ => x+1) hp, pow_two]
    exact mul_dvd_mul hqp hqErase
  have hqProd : q ∣ ∏ x ∈ P, (x+1) :=
    (dvd_pow_self q (by decide : 2 ≠ 0)).trans hqSq
  have hEqProd :
      (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=∏ x ∈ P, (x+1))
    (G:=(2^a+1)*(1+5^e)) (P:=P)
    (fun x hx => (hP x hx).1)
    hq hq2 hq5 hEqProd hqProd).2 hqSq


theorem predecessor_61_not_both
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P,p)
    (h487 : 487 ∈ P) (h1951 : 1951 ∈ P) : False := by
  exact no_shared_odd_prime_successor (q:=61) hP E h487 h1951
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Conditional on the global disjunction, no other predecessor of 61
can occur, regardless of its magnitude. -/
theorem predecessor_61_unique_of_choice
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P,p)
    (hchoice : 487 ∈ P ∨ 1951 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 61 ∣ p+1) :
    p = 487 ∨ p = 1951 := by
  rcases hchoice with h487 | h1951
  · by_cases h : p = 487
    · exact Or.inl h
    · exact False.elim (no_shared_odd_prime_successor (q:=61)
        hP E hp h487 h (by norm_num) (by decide) (by decide) hd (by decide))
  · by_cases h : p = 1951
    · exact Or.inr h
    · exact False.elim (no_shared_odd_prime_successor (q:=61)
        hP E hp h1951 h (by norm_num) (by decide) (by decide) hd (by decide))

theorem predecessor_3049_excluded
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P,p)
    (hchoice : 487 ∈ P ∨ 1951 ∈ P) : 3049 ∉ P := by
  intro hp
  rcases predecessor_61_unique_of_choice hP E hchoice hp (by decide) with h | h
  · omega
  · omega

def conditionalSupport : Finset ℕ :=
  {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,
    823,997,1249,1279,1459,1951,1993,1999,2503,2539,2557,2917,
    4999,5077,5113,5119,8191}

theorem conditional_weight_two :
    2^98 ∣ ∏ p ∈ conditionalSupport, (p+1) := by
  decide +kernel

theorem conditional_weight_five :
    5^22 ∣ ∏ p ∈ conditionalSupport, (p+1) := by
  decide +kernel

theorem conditional_support_forces_a_ge_98
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hS : conditionalSupport ⊆ P) : 98 ≤ a := by
  have hd : 2^98 ∣ ∏ p ∈ P, (p+1) :=
    conditional_weight_two.trans
      (Finset.prod_dvd_prod_of_subset conditionalSupport P (fun p : ℕ => p+1) hS)
  have heven : 2 ∣ 1+5^e := by
    have ho : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
    obtain ⟨k,hk⟩ := ho
    omega
  have hl : 2^99 ∣ 2^(a+1)*(5^e*∏ p ∈ P,p) := by
    have h := (mul_dvd_mul heven hd).mul_left (2^a+1)
    rw [← mul_assoc,E,mul_assoc] at h
    simpa only [pow_succ,Nat.mul_comm 2 (2^98)] using h
  by_contra h
  have hmore := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ 99)).trans hl
  rw [pow_succ 2 (a+1)] at hmore
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hmore
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    omega
  · obtain ⟨p,hp,h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm


#print axioms no_shared_odd_prime_successor
#print axioms predecessor_61_not_both
#print axioms predecessor_61_unique_of_choice
#print axioms predecessor_3049_excluded
#print axioms conditional_weight_two
#print axioms conditional_weight_five
#print axioms conditional_support_forces_a_ge_98

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.OwnedPredecessor
