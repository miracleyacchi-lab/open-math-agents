import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Source–successor collisions in Erdős 1052 H2

The exact balance has a squarefree odd support outside the distinguished
primes 2 and 5. Thus a prime q other than 2 or 5 cannot appear both in
a source F and in a prime successor p+1 for a simple prime p in P.

Both of the large sources F=2^a+1 and F=1+5^e obey this principle.
The resulting exclusions of a=38*odd, 42*odd, 78*odd and e=254*odd
do NOT depend on the parity of the other exponent.

Auxiliary research proof candidates; the official H2 uniform bound on
a=v₂(n) is still open. No changes to any original definition.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace SourceSuccessorCollision

/-- If a prime q divides a source F and p+1 for a simple odd
support prime p, it occurs at least twice on the LHS of the balance.
This contradicts the original kernel-proved simple_prime theorem. -/
theorem no_source_successor_collision
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (F G : ℕ)
    (E' : F*G*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {p q : ℕ} (hp : p ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqF : q ∣ F) (hqp : q ∣ p+1) : False := by
  have hqProd : q ∣ ∏ x ∈ P, (x+1) :=
    hqp.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have hqFProd : q ∣ F*(∏ x ∈ P, (x+1)) :=
    hqF.mul_right _
  have hqSq : q^2 ∣ F*(∏ x ∈ P, (x+1)) := by
    simpa only [pow_two] using mul_dvd_mul hqF hqProd
  have hEq :
      (F*(∏ x ∈ P, (x+1)))*G =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E'
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=F*(∏ x ∈ P, (x+1))) (G:=G) (P:=P)
    (fun x hx => (hP x hx).1)
    hq hq2 hq5 hEq hqFProd).2 hqSq

/-- Two different (or potentially the same) odd primes p,q
divide 2^d+1 and q also divides p+1.
No actual dyadic exponent can be an odd multiple of d. -/
theorem exclude_odd_two_multiple_by_source_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (d t p q : ℕ) (ht : Odd t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpd : p ∣ 2^d+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqd : q ∣ 2^d+1) (hqp : q ∣ p+1) :
    a ≠ d*t := by
  intro ha
  have hlift : 2^d+1 ∣ 2^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^d) 1
  have hpofa : p ∣ 2^a+1 := by
    rw [ha]
    exact hpd.trans hlift
  have hqofa : q ∣ 2^a+1 := by
    rw [ha]
    exact hqd.trans hlift
  have hEqTwo :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have hpP : p ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      hp hp2 hp5 hEqTwo hpofa).1
  exact no_source_successor_collision hP
    (2^a+1) (1+5^e) E hpP hq hq2 hq5 hqofa hqp

/-- The identical argument with the five-power component as source.
No parity restriction on the actual dyadic exponent. -/
theorem exclude_odd_five_multiple_by_source_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (d t p q : ℕ) (ht : Odd t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpd : p ∣ 5^d+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqd : q ∣ 5^d+1) (hqp : q ∣ p+1) :
    e ≠ d*t := by
  intro he
  have hlift : 5^d+1 ∣ 5^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (5^d) 1
  have hpofe : p ∣ 1+5^e := by
    rw [he]
    simpa only [Nat.add_comm] using hpd.trans hlift
  have hqofe : q ∣ 1+5^e := by
    rw [he]
    simpa only [Nat.add_comm] using hqd.trans hlift
  have hEqFive :
      (1+5^e)*((2^a+1)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hpP : p ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=1+5^e) (G:=(2^a+1)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      hp hp2 hp5 hEqFive hpofe).1
  have E' :
      (1+5^e)*(2^a+1)*(∏ x ∈ P, (x+1)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact no_source_successor_collision hP
    (1+5^e) (2^a+1) E' hpP hq hq2 hq5 hqofe hqp

/-- 457 and 229 both divide 2^38+1, and 229 divides 457+1.
Thus every odd multiple of 38 is excluded for a, for either e parity. -/
theorem no_odd_two_multiple_38
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) : a ≠ 38*t := by
  exact exclude_odd_two_multiple_by_source_successor hP E
    38 t 457 229 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide)

/-- 1429 and 13 both divide 2^42+1; 13 divides 1429+1. -/
theorem no_odd_two_multiple_42
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) : a ≠ 42*t := by
  exact exclude_odd_two_multiple_by_source_successor hP E
    42 t 1429 13 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide)

/-- 313 and 157 both divide 2^78+1, and 157 divides 313+1. -/
theorem no_odd_two_multiple_78
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) : a ≠ 78*t := by
  exact exclude_odd_two_multiple_by_source_successor hP E
    78 t 313 157 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide)

/-- 18797 and 13 both divide 5^254+1, and 13 divides 18797+1.
This rules out the even-five exponent family e=254*odd, which survives
the old displayed forbidden-divisor exponent sieve. -/
theorem no_odd_five_multiple_254
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) : e ≠ 254*t := by
  exact exclude_odd_five_multiple_by_source_successor hP E
    254 t 18797 13 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide)

#print axioms no_source_successor_collision
#print axioms exclude_odd_two_multiple_by_source_successor
#print axioms exclude_odd_five_multiple_by_source_successor
#print axioms no_odd_two_multiple_38
#print axioms no_odd_two_multiple_42
#print axioms no_odd_two_multiple_78
#print axioms no_odd_five_multiple_254

end SourceSuccessorCollision
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
