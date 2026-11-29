import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
Conditional consequences of the smallest-child global abundance bound.
The mandatory support subset is a premise here: its global abundance
certificate has not yet been formalized. No proof of H2 is claimed.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.SmallestChild

/-- An ordinary prime cannot occur both in the two-component and a
successor. No parity assumption is needed. -/
theorem no_source_successor_collision
    {a e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hs : q ∣ 2^a+1) (ht : q ∣ p+1) : False := by
  have hd : q ∣ ∏ r ∈ P, (r+1) :=
    ht.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hp)
  have hsquare : q^2 ∣ (2^a+1)*(∏ r ∈ P, (r+1)) := by
    rw [pow_two]
    exact mul_dvd_mul hs hd
  have hE : ((2^a+1)*(∏ r ∈ P, (r+1)))*(1+5^e) =
      2^(a+1)*5^e*∏ r ∈ P, r := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (fun r hr => (hP r hr).1)
    hq hq2 hq5 hE ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hsquare)).2 hsquare

/-- Lift a seed root and collide it with a mandatory successor. -/
theorem exclude_seed_of_mandatory_successor
    {a e p q d t : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hs : q ∣ 2^d+1) (ht : q ∣ p+1) (ho : Odd t) :
    a ≠ d*t := by
  intro ha
  have hl : 2^d+1 ∣ (2:ℕ)^(d*t)+1 := by
    simpa only [one_pow,pow_mul] using ho.nat_add_dvd_pow_add_pow (2^d) 1
  apply no_source_successor_collision hP E hp hq hq2 hq5 _ ht
  rw [ha]
  exact hs.trans hl

theorem not_three_dvd_a_of_mem_103
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (ha : a % 4 = 2) (h103 : 103 ∈ P) : ¬ 3 ∣ a := by
  rintro ⟨w, hw⟩
  have hx : a = 6*(a/6) := by omega
  have ht : Odd (a/6) := Nat.odd_iff.mpr (by omega)
  exact (exclude_seed_of_mandatory_successor (p:=103) (q:=13)
    (d:=6) (t:=a/6) hP E h103 (by decide) (by decide) (by decide)
    (by decide) (by decide) ht) hx

theorem not_thirteen_dvd_a_of_mem_313
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (ha : a % 4 = 2) (h313 : 313 ∈ P) : ¬ 13 ∣ a := by
  rintro ⟨w, hw⟩
  have hx : a = 26*(a/26) := by omega
  have ht : Odd (a/26) := Nat.odd_iff.mpr (by omega)
  exact (exclude_seed_of_mandatory_successor (p:=313) (q:=157)
    (d:=26) (t:=a/26) hP E h313 (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) ht) hx

/-- Two distinct successors cannot share an ordinary prime. -/
theorem no_two_successor_collision
    {a e p r q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hp : p ∈ P) (hr : r ∈ P) (hne : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hdp : q ∣ p+1) (hdr : q ∣ r+1) : False := by
  have hd : q ∣ ∏ x ∈ P.erase p, (x+1) :=
    hdr.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1)
      (Finset.mem_erase.mpr ⟨Ne.symm hne,hr⟩))
  have hs : q^2 ∣ ∏ x ∈ P, (x+1) := by
    rw [← Finset.mul_prod_erase P (fun x : ℕ => x+1) hp,pow_two]
    exact mul_dvd_mul hdp hd
  have hE : (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
      2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  exact (FiveSupport.simple_prime (fun x hx => (hP x hx).1)
    hq hq2 hq5 hE ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hs)).2 hs

theorem not_eleven_dvd_a_of_mem_13
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (ha : a % 4 = 2) (h13 : 13 ∈ P) : ¬ 11 ∣ a := by
  rintro ⟨w,hw⟩
  have hx : a = 22*(a/22) := by omega
  have ht : Odd (a/22) := Nat.odd_iff.mpr (by omega)
  have hl : 2^22+1 ∣ (2:ℕ)^(22*(a/22))+1 := by
    simpa only [one_pow,pow_mul] using ht.nat_add_dvd_pow_add_pow (2^22) 1
  have hd : 2113 ∣ 2^a+1 := by
    rw [hx]
    exact (show 2113 ∣ 2^22+1 by norm_num).trans hl
  have hE : (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
      2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have hp : 2113 ∈ P :=
    (FiveSupport.simple_prime (fun x hx => (hP x hx).1)
      (show Nat.Prime 2113 by norm_num) (by decide) (by decide) hE hd).1
  exact no_two_successor_collision (q:=7) hP E h13 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def mandatorySupport : Finset ℕ :=
  {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}

/-- Finite arithmetic part of the 2-adic budget. -/
theorem mandatory_weight_certificate :
    2^38 ∣ ∏ p ∈ mandatorySupport, (p+1) := by
  decide +kernel

/-- Once all sixteen primes are forced, the balance pays at least
38 powers of two. The membership premise remains to be formalized. -/
theorem mandatory_support_forces_a_ge_38
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hS : mandatorySupport ⊆ P) : 38 ≤ a := by
  have hd : 2^38 ∣ ∏ p ∈ P, (p+1) :=
    mandatory_weight_certificate.trans
      (Finset.prod_dvd_prod_of_subset mandatorySupport P (fun p : ℕ => p+1) hS)
  have heven : 2 ∣ 1+5^e := by
    have ho : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
    obtain ⟨k,hk⟩ := ho
    omega
  have hl : 2^39 ∣ 2^(a+1)*(5^e*∏ p ∈ P,p) := by
    have h := (mul_dvd_mul heven hd).mul_left (2^a+1)
    rw [← mul_assoc,E,mul_assoc] at h
    simpa only [pow_succ,Nat.mul_comm 2 (2^38)] using h
  by_contra h
  have hmore := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ 39)).trans hl
  rw [pow_succ 2 (a+1)] at hmore
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hmore
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    omega
  · obtain ⟨p,hp,h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm

#print axioms no_source_successor_collision
#print axioms exclude_seed_of_mandatory_successor
#print axioms not_three_dvd_a_of_mem_103
#print axioms not_thirteen_dvd_a_of_mem_313
#print axioms no_two_successor_collision
#print axioms not_eleven_dvd_a_of_mem_13
#print axioms mandatory_weight_certificate
#print axioms mandatory_support_forces_a_ge_38

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.SmallestChild
