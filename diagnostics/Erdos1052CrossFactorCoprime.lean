import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Cross-factor coprimality in the exact Erdős 1052 H2 balance

If 5 is the only repeated odd prime in a unitary-perfect number,
the two forced odd-prime sources 2^a+1 and 5^e+1 cannot share a
prime other than 2 or 5. When a>0 their gcd is therefore one.

No new axioms, sorry, untrusted evaluators, or changes to the
published parent. These are auxiliary results and do NOT establish
the original requested uniform bound on a=v₂(n).

This source is a proof CANDIDATE pending a pinned Lean build.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace CrossFactorCoprime

/-- The two large factors of the exact H2 balance cannot share an
odd prime other than 5: a common prime would square-divide their
product, but the original parent simple_prime lemma forbids this. -/
theorem no_common_odd_prime_two_five
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqa : q ∣ 2^a+1) (hqe : q ∣ 1+5^e) : False := by
  have hqprod : q ∣ (2^a+1)*(1+5^e) :=
    hqa.mul_right _
  have hqSq : q^2 ∣ (2^a+1)*(1+5^e) := by
    simpa only [pow_two] using mul_dvd_mul hqa hqe
  have hE :
      ((2^a+1)*(1+5^e))*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=(2^a+1)*(1+5^e)) (G:=∏ p ∈ P, (p+1)) (P:=P)
      (fun p hp => (hP p hp).1)
      hq hq2 hq5 hE hqprod).2 hqSq

/-- A prime common to 2^d+1 and 5^f+1 forbids the entire
Cartesian product of odd-multiple exponent families. No parity
restriction on the *actual* five-exponent e is used. -/
theorem exclude_cross_seed_odd_multiples
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t f u q : ℕ) (ht : Odd t) (hu : Odd u)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqd : q ∣ 2^d+1) (hqf : q ∣ 5^f+1) :
    ¬ (a = d*t ∧ e = f*u) := by
  rintro ⟨ha, he⟩
  have hliftTwo : 2^d+1 ∣ 2^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^d) 1
  have hliftFive : 5^f+1 ∣ 5^(f*u)+1 := by
    simpa only [one_pow,pow_mul] using
      hu.nat_add_dvd_pow_add_pow (5^f) 1
  have hdivTwo : q ∣ 2^a+1 := by
    rw [ha]
    exact hqd.trans hliftTwo
  have hdivFive : q ∣ 1+5^e := by
    rw [he]
    simpa only [Nat.add_comm] using hqf.trans hliftFive
  exact no_common_odd_prime_two_five hP E
    hq hq2 hq5 hdivTwo hdivFive

/-- 13 divides both 2^6+1=65 and 5^2+1=26. -/
theorem no_a_six_odd_and_e_two_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (s t : ℕ) (hs : Odd s) (ht : Odd t) :
    ¬ (a = 6*s ∧ e = 2*t) := by
  exact exclude_cross_seed_odd_multiples hP E
    6 s 2 t 13 hs ht
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- 313 divides both 2^78+1 and 5^4+1=626.
This excludes a=78*odd and e=4*odd simultaneously. -/
theorem no_a_seventyeight_odd_and_e_four_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (s t : ℕ) (hs : Odd s) (ht : Odd t) :
    ¬ (a = 78*s ∧ e = 4*t) := by
  exact exclude_cross_seed_odd_multiples hP E
    78 s 4 t 313 hs ht
    (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide)

/-- A third cross-factor certificate:
2953 divides 2^246+1 and 5^164+1. -/
theorem no_a_twofortysix_odd_and_e_onesixtyfour_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (s t : ℕ) (hs : Odd s) (ht : Odd t) :
    ¬ (a = 246*s ∧ e = 164*t) := by
  exact exclude_cross_seed_odd_multiples hP E
    246 s 164 t 2953 hs ht
    (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms no_common_odd_prime_two_five
#print axioms exclude_cross_seed_odd_multiples
#print axioms no_a_six_odd_and_e_two_odd
#print axioms no_a_seventyeight_odd_and_e_four_odd
#print axioms no_a_twofortysix_odd_and_e_onesixtyfour_odd

end CrossFactorCoprime
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
