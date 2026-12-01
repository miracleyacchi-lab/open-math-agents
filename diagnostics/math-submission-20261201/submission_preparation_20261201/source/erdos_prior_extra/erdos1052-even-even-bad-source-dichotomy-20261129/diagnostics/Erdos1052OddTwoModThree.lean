import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Odd dyadic exponent forces a unique 3 source and mod-3 restrictions

In the exact unmodified Erdős1052 H2 parent balance, if a is odd
then 3 divides 2^a+1, forcing 3 into the squarefree odd support.
The same prime 3 cannot also divide any p+1, hence no p in the
simple support is 2 modulo 3. This applies regardless of e's parity.

These are auxiliary proof CANDIDATES, not the requested
H2 uniform upper bound for a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace OddTwoModThree

private theorem three_dvd_two_pow_add_one
    {a : ℕ} (ha : Odd a) : 3 ∣ 2^a+1 := by
  have h := ha.nat_add_dvd_pow_add_pow 1 2
  have h3 : 3 ∣ 1+2 := by decide
  have h3' : 3 ∣ 1+2^a := h3.trans (by simpa only [one_pow] using h)
  simpa only [Nat.add_comm] using h3'

/-- Three must be in the simple odd support when the exponent
of 2 is odd, since it divides 2^a+1. -/
theorem three_in_support_of_odd_two
    {a e : ℕ} {P : Finset ℕ}
    (ha : Odd a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    3 ∈ P := by
  have hEq :
      (2^a+1)*((1+5^e)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=2^a+1) (G:=(1+5^e)*(∏ p ∈ P, (p+1))) (P:=P)
    (fun p hp => (hP p hp).1)
    Nat.prime_three (by decide) (by decide)
    hEq (three_dvd_two_pow_add_one ha)).1

/-- A second factor 3 from a successor p+1 would violate the
squarefree odd-prime budget, so p cannot be 2 modulo 3. -/
theorem no_bad_simple_odd_two
    {a e : ℕ} {P : Finset ℕ}
    (ha : Odd a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ P) :
    p % 3 ≠ 2 := by
  intro hbad
  have h3p : 3 ∣ p+1 :=
    Nat.dvd_of_mod_eq_zero (by omega)
  have h3prod : 3 ∣ ∏ x ∈ P, (x+1) :=
    h3p.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have h9src :
      9 ∣ (2^a+1)*(∏ x ∈ P, (x+1)) := by
    have h : (3:ℕ)*3 ∣ (2^a+1)*(∏ x ∈ P, (x+1)) :=
      mul_dvd_mul (three_dvd_two_pow_add_one ha) h3prod
    simpa only [show (3:ℕ)*3=9 by decide] using h
  have h9all :
      9 ∣ (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      h9src.mul_right (1+5^e)
  exact (FiveSupport.no_nine (fun x hx => (hP x hx).1)
    E) h9all

/-- A structural residue-class dichotomy covering odd a, the
parity branch not treated by the earlier odd-e lemma. -/
theorem support_three_or_one_mod_three_of_odd_two
    {a e : ℕ} {P : Finset ℕ}
    (ha : Odd a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ P) :
    p = 3 ∨ p % 3 = 1 := by
  have hbad : p % 3 ≠ 2 :=
    no_bad_simple_odd_two ha hP E hp
  by_cases hthree : p % 3 = 0
  · left
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hthree
    have heq : 3 = p :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three
        (hP p hp).1).mp hd
    exact heq.symm
  · right
    omega

#print axioms three_in_support_of_odd_two
#print axioms no_bad_simple_odd_two
#print axioms support_three_or_one_mod_three_of_odd_two

end OddTwoModThree
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
