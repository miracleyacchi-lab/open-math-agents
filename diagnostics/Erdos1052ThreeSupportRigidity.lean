import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Support rigidity around the prime 3 in Erdős1052 H2

Auxiliary lean proof candidates against the EXACT pinned ancestor.
The separate finite-prefix/tail mathematical proof that 3 must occur
for e>=2 is NOT claimed kernel accepted by this file.

The formal theorems below show:
* any p=2 (mod 3) in P forces 3 into P;
* without 3, every supported prime is 1 modulo 3;
* without 3, a=4 is impossible, by source prime 17;
* 3, when absent from both prime sources, has a predecessor
  p=2 modulo 3 in the supported successor forest;
* there is at most one such bad-mod-3 prime.
No new axiom, sorry, or changed original definitions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace ThreeSupportRigidity

/-- Any prime p≡2 (mod3) in P has 3 dividing p+1.
The already proved source/successor closure forces 3 into P. -/
theorem bad_mod_three_forces_three
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ P) (hp3 : p%3=2) : 3 ∈ P := by
  have h3p : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3prod : 3 ∣ ∏ x ∈ P, (x+1) :=
    h3p.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have hE :
      (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (a:=a) (e:=e)
    (F:=∏ x ∈ P, (x+1))
    (G:=(2^a+1)*(1+5^e)) (P:=P)
    (fun x hx => (hP x hx).1)
    Nat.prime_three (by decide) (by decide) hE h3prod).1

/-- If 3 is absent then every supported odd prime is 1 modulo 3. -/
theorem no_three_support_implies_all_one_mod_three
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (h3 : 3 ∉ P)
    {p : ℕ} (hp : p ∈ P) : p%3=1 := by
  have hn2 : p%3 ≠ 2 := by
    intro hm
    exact h3 (bad_mod_three_forces_three hP E hp hm)
  have hn0 : p%3 ≠ 0 := by
    intro hm
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hm
    have heq : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
          (hP p hp).1).mp hdiv).symm
    exact h3 (heq ▸ hp)
  omega

/-- The dyadic exponent a=4 would force 17 into P, and
17≡2 (mod3) would force 3 as well. -/
theorem no_three_support_excludes_a_four
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (h3 : 3 ∉ P) (ha : a = 4) : False := by
  have hdiv : 17 ∣ 2^a+1 := by
    rw [ha]
    norm_num
  have hEq :
      (2^a+1)*((1+5^e)*(∏ p ∈ P, (p+1))) =
        2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using E
  have h17 : 17 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1)
      (G:=(1+5^e)*(∏ p ∈ P, (p+1))) (P:=P)
      (fun p hp => (hP p hp).1)
      (by norm_num) (by decide) (by decide)
      hEq hdiv).1
  exact h3 (bad_mod_three_forces_three hP E h17 (by decide))

/-- If 3 lies in P but divides neither source factor,
it is forced to have a predecessor p in P, p≡2 (mod3). -/
theorem three_has_bad_predecessor_if_not_source
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (h3 : 3 ∈ P)
    (h2source : ¬ 3 ∣ 2^a+1)
    (h5source : ¬ 3 ∣ 1+5^e) :
    ∃ p ∈ P, p%3=2 ∧ 3 ∣ p+1 := by
  have hr : 3 ∣ 2^(a+1)*5^e*∏ p ∈ P, p := by
    have hp : 3 ∣ ∏ p ∈ P, p :=
      Finset.dvd_prod_of_mem (fun p : ℕ => p) h3
    simpa only [mul_assoc] using
      hp.mul_left (2^(a+1)*5^e)
  have hl : 3 ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    rw [E]
    exact hr
  rcases (Nat.prime_three.dvd_mul).mp hl with hsource | hsucc
  · rcases (Nat.prime_three.dvd_mul).mp hsource with h2 | h5
    · exact False.elim (h2source h2)
    · exact False.elim (h5source h5)
  · obtain ⟨p,hp,hdiv⟩ :=
      (Prime.dvd_finsetProd_iff Nat.prime_three.prime
        (fun p : ℕ => p+1)).mp hsucc
    refine ⟨p,hp,?_,hdiv⟩
    have hm : (p+1)%3=0 := Nat.mod_eq_zero_of_dvd hdiv
    omega

/-- The parent no_pair_bad forbids two distinct primes
that are 2 modulo 3 in P, regardless of a,e parity. -/
theorem bad_mod_three_support_unique
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p r : ℕ} (hp : p ∈ P) (hr : r ∈ P)
    (hp3 : p%3=2) (hr3 : r%3=2) : p = r := by
  by_contra hne
  exact FiveSupport.no_pair_bad
    (fun x hx => (hP x hx).1)
    E hp hr (Ne.symm hne) hp3 hr3


/-- Two DISTINCT prime divisors of 2^a+1 congruent to 2 mod 3
are incompatible with the exact squarefree odd-support balance,
regardless of the parity of the five-exponent e. -/
theorem no_two_bad_prime_roots_in_two_source
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hne : p ≠ q) (hp3 : p%3=2) (hq3 : q%3=2)
    (hpd : p ∣ 2^a+1) (hqd : q ∣ 2^a+1) : False := by
  have hE :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have hpP : p ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      hp hp2 hp5 hE hpd).1
  have hqP : q ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      hq hq2 hq5 hE hqd).1
  exact FiveSupport.no_pair_bad
    (fun x hx => (hP x hx).1)
    E hpP hqP (Ne.symm hne) hp3 hq3

/-- 2^14+1=5*29*113, with BOTH 29 and 113 prime and
2 mod 3. Therefore the dyadic exponent a cannot be 14
times an odd number, even when the five-exponent e is EVEN.
This extends earlier odd-e-only exclusions. -/
theorem no_odd_multiple_of_fourteen_for_any_five_parity
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) : a ≠ 14*t := by
  intro ha
  have hlift : 2^14+1 ∣ 2^(14*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^14) 1
  have h29 : 29 ∣ 2^a+1 := by
    rw [ha]
    have hd : 29 ∣ 2^14+1 := by decide
    exact hd.trans hlift
  have h113 : 113 ∣ 2^a+1 := by
    rw [ha]
    have hd : 113 ∣ 2^14+1 := by decide
    exact hd.trans hlift
  exact no_two_bad_prime_roots_in_two_source hP E
    29 113
    (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    h29 h113

#print axioms no_two_bad_prime_roots_in_two_source
#print axioms no_odd_multiple_of_fourteen_for_any_five_parity

#print axioms bad_mod_three_forces_three
#print axioms no_three_support_implies_all_one_mod_three
#print axioms no_three_support_excludes_a_four
#print axioms three_has_bad_predecessor_if_not_source
#print axioms bad_mod_three_support_unique

end ThreeSupportRigidity
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
