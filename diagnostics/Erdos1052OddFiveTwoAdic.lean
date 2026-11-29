import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# A new necessary congruence in the sole-repeated-five unitary-perfect branch

If n is unitary perfect with 5 the only repeated odd prime, and the
exponent of 5 is odd, then v₂(n) ≡ 2 (mod 4).

This rules out the surviving exponent-sieve family e=43, a=2^k
(k≥2) noted by earlier Left to Solve agents. It does NOT bound a
uniformly; values a=4k+2 remain arbitrarily large.

The proof is an actual consequence of the published kernel_balance_one,
simple_prime, no_nine, no_bad_simple_odd and prime_mod_three lemmas.
No new axiom, sorry, weakening, or finite search is used.
Kernel compilation of this new file is pending.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace OddFiveTwoAdic

private theorem three_dvd_five_plus_one_of_odd {e : ℕ} (he : Odd e) :
    3 ∣ 1 + 5^e := by
  have h := he.nat_add_dvd_pow_add_pow 1 5
  have h3 : 3 ∣ 1+5 := by decide
  exact h3.trans (by simpa only [one_pow] using h)

private theorem no_odd_two_exponent_of_odd_five_exponent
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (he : Odd e) : ¬ Odd a := by
  intro ha
  have h3a : 3 ∣ 1+2^a := by
    have h := ha.nat_add_dvd_pow_add_pow 1 2
    have h3 : 3 ∣ 1+2 := by decide
    exact h3.trans (by simpa only [one_pow] using h)
  have h3a' : 3 ∣ 2^a+1 := by simpa only [Nat.add_comm] using h3a
  have h3e : 3 ∣ 1+5^e := three_dvd_five_plus_one_of_odd he
  have h9 : 9 ∣ (2^a+1)*(1+5^e) := by
    have hd : 3*3 ∣ (2^a+1)*(1+5^e) := mul_dvd_mul h3a' h3e
    simpa only [show (3:ℕ)*3=9 by decide] using hd
  have h9all : 9 ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) :=
    h9.mul_right _
  exact (FiveSupport.no_nine (fun p hp => (hP p hp).1) E) h9all

private theorem mod_fifteen_of_four_dvd {a : ℕ} (h : a%4=0) :
    (2^a+1)%15=2 := by
  obtain ⟨t,ht⟩ : ∃ t, a=4*t := ⟨a/4, by omega⟩
  have hp : 2^a%15=1 := by
    rw [ht,pow_mul,Nat.pow_mod]
    norm_num
  omega

/-- Uniform modular obstruction: the remaining odd-five-exponent branch
must have a dyadic exponent congruent to 2 modulo 4. -/
theorem odd_five_exponent_forces_vtwo_mod_four
    {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a)
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    a%4=2 := by
  have hnotOdd : ¬ Odd a :=
    no_odd_two_exponent_of_odd_five_exponent hP E he
  have hnotFour : a%4 ≠ 0 := by
    intro hzero
    have hm15 : (2^a+1)%15=2 := mod_fifteen_of_four_dvd hzero
    have hm3 : (2^a+1)%3=2 := by omega
    have hm5 : (2^a+1)%5=2 := by omega
    obtain ⟨q,hqp,hqd,hqm⟩ :=
      FiveExponent.prime_mod_three (2^a+1) hm3
    have hqnot2 : q ≠ 2 := by
      intro heq
      subst q
      have htwo : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
      omega
    have hqnot5 : q ≠ 5 := by
      intro heq
      subst q
      have hz : (2^a+1)%5=0 := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hE' :
        (2^a+1)*((1+5^e)*(∏ p ∈ P, (p+1))) =
          2^(a+1)*5^e*∏ p ∈ P, p := by
      simpa only [mul_assoc] using E
    have hqP : q ∈ P :=
      (FiveSupport.simple_prime
        (a:=a) (e:=e) (F:=2^a+1)
        (G:=(1+5^e)*(∏ p ∈ P, (p+1))) (P:=P)
        (fun p hp => (hP p hp).1) hqp hqnot2 hqnot5 hE' hqd).1
    exact (FiveSupport.no_bad_simple_odd
      (fun p hp => (hP p hp).1) E he hqP) hqm
  have heven : a % 2=0 := by
    by_contra hn
    exact hnotOdd (Nat.odd_iff.mpr (by omega))
  omega

/-- An odd-exponent balance excludes odd multiples of any seed d for
which 2^d+1 has an odd prime q≠5 with q≡2 (mod 3). Such a prime
would belong to the squarefree support P, contradicting no_bad_simple_odd. -/
theorem exclude_two_exponent_odd_multiple
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t q : ℕ) (ht : Odd t) (hq : q.Prime)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hq3 : q % 3 = 2) (hqd : q ∣ 2^d+1) :
    a ≠ d*t := by
  intro heq
  have hlift : 2^d+1 ∣ 2^(d*t)+1 := by
    simpa only [one_pow, pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^d) 1
  have hdiv : q ∣ 2^a+1 := by
    rw [heq]
    exact hqd.trans hlift
  have hE' :
      (2^a+1)*((1+5^e)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using E
  have hqP : q ∈ P :=
    (FiveSupport.simple_prime
      (a:=a) (e:=e) (F:=2^a+1)
      (G:=(1+5^e)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1) hq hq2 hq5 hE' hdiv).1
  exact (FiveSupport.no_bad_simple_odd
    (fun p hp => (hP p hp).1) E he hqP) hq3

/-- First infinite forbidden arithmetic progression: 41 | 2^10+1. -/
theorem not_ten_times_odd
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) :
    a ≠ 10*t := by
  exact exclude_two_exponent_odd_multiple he hP E 10 t 41 ht
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Second infinite forbidden progression: 29 | 2^14+1. -/
theorem not_fourteen_times_odd
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) :
    a ≠ 14*t := by
  exact exclude_two_exponent_odd_multiple he hP E 14 t 29 ht
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The squarefree prime support P is closed under every odd prime
divisor q ≠ 5 of p+1 for p ∈ P. This closure holds for both parities
of the five-exponent e; no parity assumptions are necessary. -/
theorem support_closed_under_prime_successors
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p q : ℕ} (hp : p ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hdiv : q ∣ p+1) : q ∈ P := by
  have hdprod : q ∣ ∏ p ∈ P, (p+1) :=
    hdiv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)
  have hEq :
      (∏ p ∈ P, (p+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=∏ p ∈ P, (p+1))
    (G:=(2^a+1)*(1+5^e)) (P:=P)
    (fun p hp => (hP p hp).1)
    hq hq2 hq5 hEq hdprod).1

/-- Every prime q of odd-parity successor p+1 with q ≡ 2 (mod 3)
would be forced into the squarefree odd support, which is forbidden
when the five exponent is odd. This controls a *second generation*
of prime factors, not just factors of 5^e+1 or 2^a+1. -/
theorem no_bad_successor_prime_of_odd_five
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p q : ℕ} (hp : p ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hq3 : q%3=2) (hdiv : q ∣ p+1) : False := by
  have hqP : q ∈ P :=
    support_closed_under_prime_successors hP E hp hq hq2 hq5 hdiv
  exact (FiveSupport.no_bad_simple_odd
    (fun p hp => (hP p hp).1) E he hqP) hq3

/-- A prime dividing 5^d+1 whose successor has a bad prime factor
rules out *every odd multiple* d*t as the exponent at 5. -/
theorem exclude_odd_five_multiple_of_seed
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t q r : ℕ) (ht : Odd t)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqdiv : q ∣ 5^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hr3 : r%3=2) (hrdiv : r ∣ q+1) :
    e ≠ d*t := by
  intro heq
  have hlift : 5^d+1 ∣ 5^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (5^d) 1
  have hqofe : q ∣ 1+5^e := by
    rw [heq]
    simpa only [Nat.add_comm] using hqdiv.trans hlift
  have hEq :
      (1+5^e)*((2^a+1)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hp : q ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=1+5^e) (G:=(2^a+1)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1)
      hq hq2 hq5 hEq hqofe).1
  exact no_bad_successor_prime_of_odd_five
    he hP E hp hr hr2 hr5 hr3 hrdiv

/-- Explicitly exclude 43 as a factor of e for odd e.
This removes the previous e=43 survivor *for all dyadic exponents a*.
The finite certificate is 9547 | 5^43+1 and 11 | 9547+1. -/
theorem odd_five_exponent_not_divisible_by_43
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 43 ∣ e := by
  rintro ⟨t, ht⟩
  have htodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hemod : e%2=1 := Nat.odd_iff.mp he
    omega
  exact (exclude_odd_five_multiple_of_seed he hP E 43 t 9547 11
    htodd (by norm_num) (by decide) (by decide)
    (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ht

/-- The same second-generation obstruction rules out 11 | e for odd e;
67 | 5^11+1 and 17 | 67+1. -/
theorem odd_five_exponent_not_divisible_by_11
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 11 ∣ e := by
  rintro ⟨t, ht⟩
  have htodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hemod : e%2=1 := Nat.odd_iff.mp he
    omega
  exact (exclude_odd_five_multiple_of_seed he hP E 11 t 67 17
    htodd (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ht

/-- As above for 61: 367 | 5^61+1 and 23 | 367+1. -/
theorem odd_five_exponent_not_divisible_by_61
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 61 ∣ e := by
  rintro ⟨t, ht⟩
  have htodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hemod : e%2=1 := Nat.odd_iff.mp he
    omega
  exact (exclude_odd_five_multiple_of_seed he hP E 61 t 367 23
    htodd (by norm_num) (by decide) (by decide)
    (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ht

/-- The same successor obstruction starts from 2^d+1 and rules out
entire dyadic exponent residue classes a=d*t with odd t. -/
theorem exclude_odd_two_multiple_of_seed
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t q r : ℕ) (ht : Odd t)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqdiv : q ∣ 2^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hr3 : r%3=2) (hrdiv : r ∣ q+1) :
    a ≠ d*t := by
  intro heq
  have hlift : 2^d+1 ∣ 2^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^d) 1
  have hqofa : q ∣ 2^a+1 := by
    rw [heq]
    exact hqdiv.trans hlift
  have hEq :
      (2^a+1)*((1+5^e)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using E
  have hp : q ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1)
      hq hq2 hq5 hEq hqofa).1
  exact no_bad_successor_prime_of_odd_five
    he hP E hp hr hr2 hr5 hr3 hrdiv

/-- 109 | 2^18+1; 11 | 109+1. -/
theorem odd_five_exponent_excludes_eighteen_times_odd
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) :
    a ≠ 18*t := by
  exact exclude_odd_two_multiple_of_seed he hP E 18 t 109 11
    ht (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- 229 | 2^38+1; 23 | 229+1. -/
theorem odd_five_exponent_excludes_thirtyeight_times_odd
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) :
    a ≠ 38*t := by
  exact exclude_odd_two_multiple_of_seed he hP E 38 t 229 23
    ht (by norm_num) (by decide) (by decide)
    (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Apply the balance obstruction directly to actual unitary-perfect
numbers with 5 as their unique repeated odd prime. -/
theorem unitary_perfect_odd_five_forces_vtwo_mod_four
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) :
    padicValNat 2 n % 4 = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2div : 2 ∣ n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have ha : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 h2div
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
  have hr := odd_five_exponent_forces_vtwo_mod_four ha he hP E
  simpa only [Nat.factorization_def n Nat.prime_two] using hr

#print axioms support_closed_under_prime_successors
#print axioms no_bad_successor_prime_of_odd_five
#print axioms exclude_odd_five_multiple_of_seed
#print axioms odd_five_exponent_not_divisible_by_43
#print axioms odd_five_exponent_not_divisible_by_11
#print axioms odd_five_exponent_not_divisible_by_61
#print axioms exclude_odd_two_multiple_of_seed
#print axioms odd_five_exponent_excludes_eighteen_times_odd
#print axioms odd_five_exponent_excludes_thirtyeight_times_odd
#print axioms exclude_two_exponent_odd_multiple
#print axioms not_ten_times_odd
#print axioms not_fourteen_times_odd
#print axioms odd_five_exponent_forces_vtwo_mod_four
#print axioms unitary_perfect_odd_five_forces_vtwo_mod_four


/-- If the five exponent is odd, a prime in P that is 1 mod 3 and
3 mod 8 must be 4 mod 5.  This excludes whole prime residue classes
without factoring large successor integers. -/
theorem no_support_prime_mod_eight_three_without_five
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ P)
    (hp3 : p%3=1) (hp8 : p%8=3)
    (hp5 : p%5 ≠ 4) : False := by
  let u := (p+1)/4
  have heq : p+1 = 4*u := by
    dsimp [u]
    omega
  have hu3 : u%3=2 := by omega
  have hu2 : u%2=1 := by omega
  have hu5 : u%5 ≠ 0 := by
    intro hz
    omega
  obtain ⟨q,hqp,hqd,hqm⟩ :=
    FiveExponent.prime_mod_three u hu3
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hz : u%2=0 := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hq5 : q ≠ 5 := by
    intro h
    subst q
    have hz : u%5=0 := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hqd' : q ∣ p+1 := by
    refine hqd.trans ?_
    refine ⟨4, ?_⟩
    omega
  exact no_bad_successor_prime_of_odd_five
    he hP E hp hqp hq2 hq5 hqm hqd'

/-- Positive form of the residue obstruction. -/
theorem support_prime_mod_eight_three_forces_five
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ P)
    (hp3 : p%3=1) (hp8 : p%8=3) : p%5=4 := by
  by_contra h
  exact no_support_prime_mod_eight_three_without_five
    he hP E hp hp3 hp8 h

/-- 1627 divides 5^271+1, and 11 divides 1627+1. -/
theorem odd_five_exponent_not_divisible_by_271
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 271 ∣ e := by
  rintro ⟨t, ht⟩
  have htodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hemod : e%2=1 := Nat.odd_iff.mp he
    omega
  exact (exclude_odd_five_multiple_of_seed he hP E 271 t 1627 11
    htodd (by norm_num) (by decide) (by decide)
    (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ht

/-- 28867 divides 5^283+1, and 1031 divides 28867+1. -/
theorem odd_five_exponent_not_divisible_by_283
    {a e : ℕ} {P : Finset ℕ}
    (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 283 ∣ e := by
  rintro ⟨t, ht⟩
  have htodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hemod : e%2=1 := Nat.odd_iff.mp he
    omega
  exact (exclude_odd_five_multiple_of_seed he hP E 283 t 28867 1031
    htodd (by norm_num) (by decide) (by decide)
    (by decide +kernel)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)) ht

#print axioms no_support_prime_mod_eight_three_without_five
#print axioms support_prime_mod_eight_three_forces_five
#print axioms odd_five_exponent_not_divisible_by_271
#print axioms odd_five_exponent_not_divisible_by_283


/-- General no-collision principle for different prime successors in P.
This uses only the original squarefree odd support, not parity of e. -/
theorem no_shared_successor_odd_prime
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

/-- A forbidden triangle: both q and r divide p+1 but q also
divides r+1. Closure forces r into P, creating a repeated q. -/
theorem no_prime_successor_triangle
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p r q : ℕ} (hp : p ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hrdiv : r ∣ p+1) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) : False := by
  have hrP : r ∈ P :=
    support_closed_under_prime_successors hP E hp hr hr2 hr5 hrdiv
  exact no_shared_successor_odd_prime hP E hp hrP
    hpr hq hq2 hq5 hqp hqr

/-- A triangle obstruction can be propagated through any odd
multiple of the initial five-power exponent, with no parity
assumption on the actual exponent e. -/
theorem exclude_odd_multiple_five_by_triangle
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t p r q : ℕ) (ht : Odd t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpd : p ∣ 5^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hrdiv : r ∣ p+1) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) :
    e ≠ d*t := by
  intro heq
  have hlift : 5^d+1 ∣ 5^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (5^d) 1
  have hpofe : p ∣ 1+5^e := by
    rw [heq]
    simpa only [Nat.add_comm] using hpd.trans hlift
  have hEqFive :
      (1+5^e)*((2^a+1)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hpP : p ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=1+5^e) (G:=(2^a+1)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1)
      hp hp2 hp5 hEqFive hpofe).1
  exact no_prime_successor_triangle hP E hpP
    hr hr2 hr5 hrdiv hpr hq hq2 hq5 hqp hqr

/-- Even exponent 68, and every odd multiple of it, is impossible.
137 | 5^68+1; 23,3 | 138; 3 | 24. -/
theorem no_odd_multiple_of_68
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : e ≠ 68*t := by
  exact exclude_odd_multiple_five_by_triangle hP E
    68 t 137 23 3 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Even exponent 86 is also excluded in every odd multiple.
173 | 5^86+1; 29,3 | 174; 3 | 30. -/
theorem no_odd_multiple_of_86
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : e ≠ 86*t := by
  exact exclude_odd_multiple_five_by_triangle hP E
    86 t 173 29 3 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Odd exponent 379 is excluded in every odd multiple.
4549 | 5^379+1; 13,7 | 4550; 7 | 14. -/
theorem no_odd_multiple_of_379
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : e ≠ 379*t := by
  exact exclude_odd_multiple_five_by_triangle hP E
    379 t 4549 13 7 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms no_shared_successor_odd_prime
#print axioms no_prime_successor_triangle
#print axioms exclude_odd_multiple_five_by_triangle
#print axioms no_odd_multiple_of_68
#print axioms no_odd_multiple_of_86
#print axioms no_odd_multiple_of_379


/-- An odd multiple of a dyadic seed is impossible whenever
2^d+1 has a forbidden successor triangle in its forced support.
This excludes whole infinite a=v₂(n) families and works for both
parities of the five-exponent e. -/
theorem exclude_odd_multiple_two_by_triangle
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (d t p r q : ℕ) (ht : Odd t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpd : p ∣ 2^d+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hrdiv : r ∣ p+1) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) :
    a ≠ d*t := by
  intro heq
  have hlift : 2^d+1 ∣ 2^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^d) 1
  have hpofa : p ∣ 2^a+1 := by
    rw [heq]
    exact hpd.trans hlift
  have hEqTwo :
      (2^a+1)*((1+5^e)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using E
  have hpP : p ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1)
      hp hp2 hp5 hEqTwo hpofa).1
  exact no_prime_successor_triangle hP E hpP
    hr hr2 hr5 hrdiv hpr hq hq2 hq5 hqp hqr

/-- Dyadic exponent a=34*t with odd t is impossible independent
of the parity of the five exponent. 137 | 2^34+1. -/
theorem no_odd_multiple_two_of_34
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : a ≠ 34*t := by
  exact exclude_odd_multiple_two_by_triangle hP E
    34 t 137 23 3 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Dyadic exponent a=86*t with odd t is impossible regardless
of the parity of e. 173 | 2^86+1. -/
theorem no_odd_multiple_two_of_86
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : a ≠ 86*t := by
  exact exclude_odd_multiple_two_by_triangle hP E
    86 t 173 29 3 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Dyadic exponent a=758*t with odd t is impossible for either
parity of e. 4549 | 2^758+1, and 7|4550, 13|4550, 7|14. -/
theorem no_odd_multiple_two_of_758
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (t : ℕ) (ht : Odd t) : a ≠ 758*t := by
  exact exclude_odd_multiple_two_by_triangle hP E
    758 t 4549 13 7 ht
    (by norm_num) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms exclude_odd_multiple_two_by_triangle
#print axioms no_odd_multiple_two_of_34
#print axioms no_odd_multiple_two_of_86
#print axioms no_odd_multiple_two_of_758

end OddFiveTwoAdic

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
