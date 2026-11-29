import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Isolated Lean candidate: when a=22, e cannot be twice an odd number

Uses the exact upstream parent balance and the pinned Mathlib. The
two independent sources 2^22+1 and 5^(2t)+1 force two *different*
primes (2113 and 13) into the squarefree odd support. Their successors
both contain 7, giving a forbidden duplicate odd prime.

This is NOT the full original assigned H2 uniform upper-bound proof.
It is one finite-branch exclusion, awaiting pinned kernel acceptance.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace TwentyTwoEvenFive

/-- Distinct support primes cannot have a common successor prime q≠2,5:
then q² divides the successor product, contradicting the immutable
ancestor's `FiveSupport.simple_prime`. -/
theorem no_shared_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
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

/-- Under the actual unitary balance, a=22 and e=2*(odd) cannot
simultaneously hold. 2113 | 2^22+1, 13 | 5^2+1,
and 7 divides both 2114 and 14. -/
theorem no_twenty_two_with_five_exponent_twice_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t)
    (ha : a=22) (he : e=2*t) : False := by
  have h2113div : 2113 ∣ 2^a+1 := by
    rw [ha]
    norm_num
  have h13lift : 5^2+1 ∣ 5^(2*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (5^2) 1
  have h13div : 13 ∣ 1+5^e := by
    rw [he]
    have hb : 13 ∣ 5^2+1 := by decide
    simpa only [Nat.add_comm] using hb.trans h13lift
  have hEqTwo :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have hp2113 : 2113 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      (by norm_num) (by decide) (by decide) hEqTwo h2113div).1
  have hEqFive :
      (1+5^e)*((2^a+1)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hp13 : 13 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=1+5^e) (G:=(2^a+1)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      (by decide) (by decide) (by decide) hEqFive h13div).1
  exact no_shared_successor hP E hp2113 hp13
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)


/-- An application with the ORIGINAL FormalConjectures predicate:
no unitary-perfect n with 5 the only repeated odd prime can have
v2(n)=22 and v5(n)=2*t for odd t. -/
theorem unitary_perfect_no_twenty_two_with_five_twice_odd
    {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (ht : Odd t)
    (ha : n.factorization 2 = 22)
    (he : n.factorization 5 = 2*t) : False := by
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
  exact no_twenty_two_with_five_exponent_twice_odd hP E t ht ha he

#print axioms unitary_perfect_no_twenty_two_with_five_twice_odd

#print axioms no_shared_successor
#print axioms no_twenty_two_with_five_exponent_twice_odd

end TwentyTwoEvenFive
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
