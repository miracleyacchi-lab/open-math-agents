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
  have h := Odd.nat_add_dvd_pow_add_pow 1 5 he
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
    have h := Odd.nat_add_dvd_pow_add_pow 1 2 ha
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
      Odd.nat_add_dvd_pow_add_pow (2^d) 1 ht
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

#print axioms exclude_two_exponent_odd_multiple
#print axioms not_ten_times_odd
#print axioms not_fourteen_times_odd
#print axioms odd_five_exponent_forces_vtwo_mod_four
#print axioms unitary_perfect_odd_five_forces_vtwo_mod_four

end OddFiveTwoAdic

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
