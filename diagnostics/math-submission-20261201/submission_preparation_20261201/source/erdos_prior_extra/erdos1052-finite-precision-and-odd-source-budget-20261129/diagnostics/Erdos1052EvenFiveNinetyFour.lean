import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Even five-exponent successor obstruction, e = 94 * odd

For the exact unitary-perfect balance with the only repeated odd
prime 5, the entire exponent class e=94*t with t odd is forbidden.
This is relevant to assigned H2: e=94 passes its listed finite
residue filters, and 8 does not divide 94.

12409 is prime and divides 5^94+1; 17 is prime and divides
12409+1. But 9 divides 17+1, which violates the merged no_nine
consequence of the original unitary-perfect balance. This argument
does NOT assume that e is odd, unlike earlier odd-e obstructions.

This source is new and has not yet passed pinned Lean verification.
It is a supplementary obstruction, not a uniform upper bound for a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace EvenFiveNinetyFour

/-- The squarefree odd support forces each p+1 to have *no*
square of an odd prime q≠5. This is independent of the parity
of e and strengthens the original exclusion of 9. -/
theorem odd_prime_square_not_divisor_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p q : ℕ} (hp : p ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    ¬ q^2 ∣ p+1 := by
  intro hsq
  have hq2Prod : q^2 ∣ ∏ p ∈ P, (p+1) :=
    hsq.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)
  have hqProd : q ∣ ∏ p ∈ P, (p+1) :=
    (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2Prod
  have hEqProd :
      (∏ p ∈ P, (p+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=∏ p ∈ P, (p+1))
      (G:=(2^a+1)*(1+5^e)) (P:=P)
      (fun p hp => (hP p hp).1)
      hq hq2 hq5 hEqProd hqProd).2 hq2Prod

/-- The prime-successor graph has no collisions: a given odd prime
q≠5 cannot divide p+1 and r+1 for two *different* members
p and r of the squarefree support P. Unlike the no_pair_bad
lemma, this holds for every odd q≠5, not only for q=3. -/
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

/-- In particular 17 can never occur among the simple odd primes:
17+1=18 is divisible by 3^2. -/
theorem seventeen_not_in_simple_support
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    17 ∉ P := by
  intro hp
  have h9 : (3:ℕ)^2 ∣ 17+1 := by decide
  exact (odd_prime_square_not_divisor_successor hP E hp
      Nat.prime_three (by decide) (by decide)) h9

/-- If a prime q divides the five-power component, and a prime r
divides q+1 with 9 | r+1, the support would force 9 into the
unitary divisor product, contradicting squarefreeness of the
repeated-odd-prime-free support. The exponent e can have either parity. -/
theorem exclude_odd_multiple_by_nine_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t q r : ℕ) (ht : Odd t)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqd : q ∣ 5^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hrd : r ∣ q+1)
    (h9 : 9 ∣ r+1) :
    e ≠ d*t := by
  intro heq
  have hlift : 5^d+1 ∣ 5^(d*t)+1 := by
    simpa only [one_pow, pow_mul] using
      ht.nat_add_dvd_pow_add_pow (5^d) 1
  have hd5 : q ∣ 1+5^e := by
    rw [heq]
    simpa only [Nat.add_comm] using hqd.trans hlift
  have hEqFive :
      (1+5^e)*((2^a+1)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hqP : q ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=1+5^e) (G:=(2^a+1)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1)
      hq hq2 hq5 hEqFive hd5).1
  have hrProd : r ∣ ∏ p ∈ P, (p+1) :=
    hrd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hqP)
  have hEqProd :
      (∏ p ∈ P, (p+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hrP : r ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=∏ p ∈ P, (p+1)) (G:=(2^a+1)*(1+5^e)) (P:=P)
      (fun p hp => (hP p hp).1)
      hr hr2 hr5 hEqProd hrProd).1
  have h9Prod : 9 ∣ ∏ p ∈ P, (p+1) :=
    h9.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hrP)
  have h9All : 9 ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    simpa only [mul_assoc] using
      (h9Prod.mul_left ((2^a+1)*(1+5^e)))
  exact (FiveSupport.no_nine (fun p hp => (hP p hp).1) E) h9All

/-- The official H2 exponent e=94 is impossible when 5 is the only
repeated odd prime. More generally, every odd multiple of 94 is excluded. -/
theorem no_odd_multiple_of_94
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : e ≠ 94*t := by
  exact exclude_odd_multiple_by_nine_successor hP E
    94 t 12409 17 ht
    (by norm_num) (by decide) (by decide)
    (by norm_num)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Apply the e=94 exclusion to the untouched FormalConjectures
IsUnitaryPerfect predicate and one-repeated-odd-prime support condition. -/
theorem unitary_perfect_no_odd_multiple_of_94
    {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (ht : Odd t) : n.factorization 5 ≠ 94*t := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 →
      n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr5 ((hunique r).mp
        ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h5sq := ((hunique 5).mpr rfl).2.2
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans h5sq, hn0⟩
  obtain ⟨hP,E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
      hn h5 (by decide) hs
  exact no_odd_multiple_of_94 hP E t ht

#print axioms odd_prime_square_not_divisor_successor
#print axioms no_shared_odd_prime_successor
#print axioms seventeen_not_in_simple_support
#print axioms exclude_odd_multiple_by_nine_successor
#print axioms no_odd_multiple_of_94
#print axioms unitary_perfect_no_odd_multiple_of_94

end EvenFiveNinetyFour
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
