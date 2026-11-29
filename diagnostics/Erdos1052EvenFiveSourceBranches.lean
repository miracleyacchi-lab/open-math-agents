import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Correct H2 even-e source branches and new cross-source collisions

For even e with 8 not dividing e, the only possible classes are
e=2*(odd) (13|5^e+1) and e=4*(odd) (313|5^e+1).
The formerly suggested statement "13 divides 5^e+1 for ALL even e"
is FALSE (e=4 is a counterexample).

The original immutable unitary-perfect balance implies that no
ordinary odd prime can repeat across either source and successor
factors. We use this to exclude a=750*(odd), a=778*(odd) in BOTH
even-e branches, beyond the former finite a<=240 arithmetic scan.

These are AUXILIARY Lean proof CANDIDATES and not the original
H2 a-upper-bound theorem. No original definition or axiom is changed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace EvenFiveSourceBranches

private theorem lift_odd_power (b d t : ℕ) (ht : Odd t) :
    b^d+1 ∣ b^(d*t)+1 := by
  simpa only [one_pow,pow_mul] using
    ht.nat_add_dvd_pow_add_pow (b^d) 1

private theorem source_two_member
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdiv : p ∣ 2^a+1) : p ∈ P := by
  have hE :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1)))
    (P:=P) (fun x hx => (hP x hx).1)
    hp hp2 hp5 hE hdiv).1

private theorem source_five_member
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hdiv : q ∣ 1+5^e) : q ∈ P := by
  have hE :
      (1+5^e)*((2^a+1)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=1+5^e) (G:=(2^a+1)*(∏ x ∈ P, (x+1)))
    (P:=P) (fun x hx => (hP x hx).1)
    hq hq2 hq5 hE hdiv).1

private theorem successor_member
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {p q : ℕ} (hp : p ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hdiv : q ∣ p+1) : q ∈ P := by
  have hqprod : q ∣ ∏ x ∈ P, (x+1) :=
    hdiv.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have hE :
      (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=∏ x ∈ P, (x+1)) (G:=(2^a+1)*(1+5^e))
    (P:=P) (fun x hx => (hP x hx).1)
    hq hq2 hq5 hE hqprod).1

/-- A single ordinary prime cannot occur in BOTH sources. -/
theorem no_common_source_odd_prime
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (h2 : q ∣ 2^a+1) (h5 : q ∣ 1+5^e) : False := by
  have hqprod : q ∣ (2^a+1)*(1+5^e) := h2.mul_right _
  have hqSq : q^2 ∣ (2^a+1)*(1+5^e) := by
    simpa only [pow_two] using mul_dvd_mul h2 h5
  have hE :
      ((2^a+1)*(1+5^e))*(∏ x ∈ P, (x+1)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=(2^a+1)*(1+5^e))
    (G:=∏ x ∈ P, (x+1)) (P:=P)
    (fun x hx => (hP x hx).1)
    hq hq2 hq5 hE hqprod).2 hqSq

/-- A five-source ordinary prime cannot also occur in p+1. -/
theorem no_five_source_successor_overlap
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {p q : ℕ} (hp : p ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqFive : q ∣ 1+5^e) (hqp : q ∣ p+1) : False := by
  have hqprod : q ∣ ∏ x ∈ P, (x+1) :=
    hqp.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have hqF : q ∣ (1+5^e)*(∏ x ∈ P, (x+1)) :=
    hqFive.mul_right _
  have hqSq : q^2 ∣ (1+5^e)*(∏ x ∈ P, (x+1)) := by
    simpa only [pow_two] using mul_dvd_mul hqFive hqprod
  have hE :
      ((1+5^e)*(∏ x ∈ P, (x+1)))*(2^a+1) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=(1+5^e)*(∏ x ∈ P, (x+1)))
    (G:=2^a+1) (P:=P)
    (fun x hx => (hP x hx).1)
    hq hq2 hq5 hE hqF).2 hqSq

/-- Two distinct supported primes cannot share an odd successor
other than 5, by squarefreeness of the entire left product. -/
theorem no_distinct_shared_successor
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    {p r q : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hpr : p ≠ r)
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
  have hE :
      (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=∏ x ∈ P, (x+1))
    (G:=(2^a+1)*(1+5^e)) (P:=P)
    (fun x hx => (hP x hx).1)
    hq hq2 hq5 hE hqProd).2 hqSq

private theorem no_79_overlap_from_five_four_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (u : ℕ) (hu : Odd u) (he : e=4*u)
    {p : ℕ} (hp : p ∈ P) (hpr : p ≠ 157)
    (h79 : 79 ∣ p+1) : False := by
  have h313 : 313 ∣ 1+5^e := by
    rw [he]
    have hbase : 313 ∣ 5^4+1 := by decide
    simpa only [Nat.add_comm] using
      hbase.trans (lift_odd_power 5 4 u hu)
  have h313P : 313 ∈ P :=
    source_five_member hP E (by norm_num) (by decide) (by decide) h313
  have h157P : 157 ∈ P :=
    successor_member hP E h313P
      (by norm_num) (by decide) (by decide)
      (show 157 ∣ 313+1 by decide)
  exact no_distinct_shared_successor hP E hp h157P hpr
    (by norm_num) (by decide) (by decide)
    h79 (by decide)

/-- If e=2*odd and a=750*odd, the source 13 is duplicated. -/
theorem exclude_a750_when_e_two_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t u : ℕ) (ht : Odd t) (hu : Odd u) :
    ¬ (a=750*t ∧ e=2*u) := by
  rintro ⟨ha,he⟩
  have h13Two : 13 ∣ 2^a+1 := by
    rw [ha]
    exact (show 13 ∣ 2^750+1 by decide +kernel).trans
      (lift_odd_power 2 750 t ht)
  have h13Five : 13 ∣ 1+5^e := by
    rw [he]
    simpa only [Nat.add_comm] using
      (show 13 ∣ 5^2+1 by decide).trans
        (lift_odd_power 5 2 u hu)
  exact no_common_source_odd_prime hP E
    (by decide) (by decide) (by decide) h13Two h13Five

/-- If e=4*odd and a=750*odd, 3001 and 157 have
the SAME 79 successor, while 313 is forced by 5^e+1. -/
theorem exclude_a750_when_e_four_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t u : ℕ) (ht : Odd t) (hu : Odd u) :
    ¬ (a=750*t ∧ e=4*u) := by
  rintro ⟨ha,he⟩
  have hpdiv : 3001 ∣ 2^a+1 := by
    rw [ha]
    exact (show 3001 ∣ 2^750+1 by decide +kernel).trans
      (lift_odd_power 2 750 t ht)
  have hpP : 3001 ∈ P :=
    source_two_member hP E (by norm_num) (by decide) (by decide) hpdiv
  exact no_79_overlap_from_five_four_odd hP E
    u hu he hpP (by decide) (by decide)

/-- If e=2*odd and a=778*odd, 13 divides 51349+1
and is ALSO a source divisor of 5^e+1. -/
theorem exclude_a778_when_e_two_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t u : ℕ) (ht : Odd t) (hu : Odd u) :
    ¬ (a=778*t ∧ e=2*u) := by
  rintro ⟨ha,he⟩
  have hpdiv : 51349 ∣ 2^a+1 := by
    rw [ha]
    exact (show 51349 ∣ 2^778+1 by decide +kernel).trans
      (lift_odd_power 2 778 t ht)
  have hpP : 51349 ∈ P :=
    source_two_member hP E (by norm_num) (by decide) (by decide) hpdiv
  have h13Five : 13 ∣ 1+5^e := by
    rw [he]
    simpa only [Nat.add_comm] using
      (show 13 ∣ 5^2+1 by decide).trans
        (lift_odd_power 5 2 u hu)
  exact no_five_source_successor_overlap hP E hpP
    (by decide) (by decide) (by decide)
    h13Five (by decide)

/-- If e=4*odd and a=778*odd, two distinct supported
prime successors (of 51349 and 157) BOTH contain 79. -/
theorem exclude_a778_when_e_four_odd
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t u : ℕ) (ht : Odd t) (hu : Odd u) :
    ¬ (a=778*t ∧ e=4*u) := by
  rintro ⟨ha,he⟩
  have hpdiv : 51349 ∣ 2^a+1 := by
    rw [ha]
    exact (show 51349 ∣ 2^778+1 by decide +kernel).trans
      (lift_odd_power 2 778 t ht)
  have hpP : 51349 ∈ P :=
    source_two_member hP E (by norm_num) (by decide) (by decide) hpdiv
  exact no_79_overlap_from_five_four_odd hP E
    u hu he hpP (by decide) (by decide)


/-- The EXACT residual-H2 parity hypothesis (even e but 8 does
not divide e) is exhausted by e=2*odd and e=4*odd.
The previously proved source-collision lemmas therefore rule out
EVERY odd multiple of dyadic seed 750 in this entire even-e branch. -/
theorem exclude_a750_in_H2_even_five_branch
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (he : Even e) (h8 : ¬ 8 ∣ e)
    (t : ℕ) (ht : Odd t) :
    a ≠ 750*t := by
  intro ha
  have he2 : e%2=0 := Nat.even_iff.mp he
  have h8mod : e%8 ≠ 0 := by
    intro hz
    exact h8 (Nat.dvd_of_mod_eq_zero hz)
  by_cases h4 : e%4=2
  · have hu : Odd (e/2) := Nat.odd_iff.mpr (by omega)
    have heq : e=2*(e/2) := by omega
    exact (exclude_a750_when_e_two_odd hP E t (e/2) ht hu) ⟨ha,heq⟩
  · have hm : e%8=4 := by omega
    have hu : Odd (e/4) := Nat.odd_iff.mpr (by omega)
    have heq : e=4*(e/4) := by omega
    exact (exclude_a750_when_e_four_odd hP E t (e/4) ht hu) ⟨ha,heq⟩

/-- The same unconditional-in-e-subclass exclusion of a=778*odd
throughout the original H2 even-e, 8-not-dividing-e branch. -/
theorem exclude_a778_in_H2_even_five_branch
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (he : Even e) (h8 : ¬ 8 ∣ e)
    (t : ℕ) (ht : Odd t) :
    a ≠ 778*t := by
  intro ha
  have he2 : e%2=0 := Nat.even_iff.mp he
  have h8mod : e%8 ≠ 0 := by
    intro hz
    exact h8 (Nat.dvd_of_mod_eq_zero hz)
  by_cases h4 : e%4=2
  · have hu : Odd (e/2) := Nat.odd_iff.mpr (by omega)
    have heq : e=2*(e/2) := by omega
    exact (exclude_a778_when_e_two_odd hP E t (e/2) ht hu) ⟨ha,heq⟩
  · have hm : e%8=4 := by omega
    have hu : Odd (e/4) := Nat.odd_iff.mpr (by omega)
    have heq : e=4*(e/4) := by omega
    exact (exclude_a778_when_e_four_odd hP E t (e/4) ht hu) ⟨ha,heq⟩

#print axioms exclude_a750_in_H2_even_five_branch
#print axioms exclude_a778_in_H2_even_five_branch

#print axioms no_common_source_odd_prime
#print axioms no_five_source_successor_overlap
#print axioms no_distinct_shared_successor
#print axioms exclude_a750_when_e_two_odd
#print axioms exclude_a750_when_e_four_odd
#print axioms exclude_a778_when_e_two_odd
#print axioms exclude_a778_when_e_four_odd

end EvenFiveSourceBranches
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
