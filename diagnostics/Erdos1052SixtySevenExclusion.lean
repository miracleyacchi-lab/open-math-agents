import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib
import Mathlib.Tactic.Primality

/-!
# Second-generation prime-successor obstruction: odd e is not divisible by 67

Conditional on the original merged unitary-perfect balance, if 5 is
the sole repeated odd prime and the exponent e of 5 is odd, 67 ∤ e.

The arithmetic witness Q=(5^67+1)/6 is a 47-decimal-digit prime.
Its complete recursive Lucas/Pratt certificate is recorded below,
with an independent, standard-library-only verifier in
diagnostics/erdos1052_e67_pratt_certificate.py.

IMPORTANT: This Lean source is a new candidate pending actual kernel
compilation. It proves a supplementary statement, NOT assigned H2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace SixtySevenCertificate

private def Q : ℕ := 11293772630057337854244300009061892827351888021

/-- Lucas/Pratt primality proof. Every listed factor of Q-1 is prime,
and the listed roots have multiplicative order n-1 modulo n. -/
theorem Q_prime : Nat.Prime Q := by
  unfold Q
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors :=
      [2, 3, 5, 7, 23, 31, 67, 199, 5281, 595123,
       12207031, 190771747, 386478495679] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 5855734783] },
    .lucas { root := 3, primeFactors := [2, 3, 103, 38993] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 71, 3701] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 71, 521] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 71, 127] },
    .lucas { root := 3, primeFactors := [2, 2437] },
    .lucas { root := 2, primeFactors := [2, 3, 643] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 11] },
    .lucas { root := 2, primeFactors := [2, 5, 37] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29] }
  ])

private theorem Q_divides_five_pow_sixtyseven_add_one : Q ∣ 5^67+1 := by
  unfold Q
  norm_num

private theorem sevensevenone_seven_divides_Q_add_one : 7717 ∣ Q+1 := by
  unfold Q
  norm_num

private theorem prime_7717 : Nat.Prime 7717 := by
  norm_num

/-- The prime-support closure can be iterated twice: a prime q of
5^d+1 forces r | q+1 into P, which forces s | r+1 into P.
If e is odd, a prime s ≡ 2 (mod 3) violates no_bad_simple_odd. -/
theorem exclude_odd_multiple_by_two_successors
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t q r s : ℕ) (ht : Odd t)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqd : q ∣ 5^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hrd : r ∣ q+1)
    (hs : s.Prime) (hs2 : s ≠ 2) (hs5 : s ≠ 5)
    (hs3 : s%3=2) (hsd : s ∣ r+1) :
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
  have hEqProd :
      (∏ p ∈ P, (p+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hrProd : r ∣ ∏ p ∈ P, (p+1) :=
    hrd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hqP)
  have hrP : r ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=∏ p ∈ P, (p+1)) (G:=(2^a+1)*(1+5^e)) (P:=P)
      (fun p hp => (hP p hp).1)
      hr hr2 hr5 hEqProd hrProd).1
  have hsProd : s ∣ ∏ p ∈ P, (p+1) :=
    hsd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hrP)
  have hsP : s ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=∏ p ∈ P, (p+1)) (G:=(2^a+1)*(1+5^e)) (P:=P)
      (fun p hp => (hP p hp).1)
      hs hs2 hs5 hEqProd hsProd).1
  exact (FiveSupport.no_bad_simple_odd
    (fun p hp => (hP p hp).1) E he hsP) hs3

/-- New odd-e divisor exclusion. Unlike the old residue filters,
this uses two iterations of forced odd-prime support. -/
theorem odd_five_exponent_not_divisible_by_67
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 67 ∣ e := by
  rintro ⟨t, hte⟩
  have htodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hmod : e%2=1 := Nat.odd_iff.mp he
    omega
  have h67 :
      e ≠ 67*t :=
    exclude_odd_multiple_by_two_successors he hP E
      67 t Q 7717 17 htodd
      Q_prime (by decide) (by decide)
      Q_divides_five_pow_sixtyseven_add_one
      prime_7717 (by decide) (by decide)
      sevensevenone_seven_divides_Q_add_one
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h67 hte

/-- Connect the odd-exponent 67 obstruction directly to the original
FormalConjectures predicate IsUnitaryPerfect and the *exact* H2
one-repeated-odd-prime condition, without altering either definition. -/
theorem unitary_perfect_odd_five_not_divisible_by_67
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) :
    ¬ 67 ∣ n.factorization 5 := by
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
  exact odd_five_exponent_not_divisible_by_67 he hP E

#print axioms Q_prime
#print axioms prime_7717
#print axioms exclude_odd_multiple_by_two_successors
#print axioms odd_five_exponent_not_divisible_by_67
#print axioms unitary_perfect_odd_five_not_divisible_by_67

end SixtySevenCertificate
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
