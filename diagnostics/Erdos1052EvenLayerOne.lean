import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
Elementary consequences of the root-13 global abundance certificate.
The global analytic bound and finite candidate-list implication are NOT
formalized here. These lemmas deliberately keep that premise explicit.
No assertion of H2 or of kernel acceptance of this scratch file.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.EvenLayerOne

theorem odd_a_no_bad_support {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) {p : ℕ} (hp : p ∈ P) : p % 3 ≠ 2 := by
  intro hbad
  have h3 : 3 ∣ 2^a+1 := by
    simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have hp3 : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hprod : 3 ∣ ∏ x ∈ P, (x+1) :=
    hp3.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have h9 : 9 ∣ (2^a+1)*(∏ x ∈ P,(x+1)) := by
    exact mul_dvd_mul h3 hprod
  apply FiveSupport.no_nine hP E
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h9.mul_right (1+5^e)

/-- For any odd m with the displayed modular certificate, the prime
cannot divide the two-source when a is divisible by four. -/
theorem no_seed_of_four_dvd {q m a : ℕ} (hq : 2 < q)
    (hm : Odd m) (hcert : (2:ℕ)^(4*m) % q = 1)
    (ha : 4 ∣ a) : ¬ q ∣ 2^a+1 := by
  obtain ⟨t, rfl⟩ := ha
  intro hd
  have hlift : 2^(4*t)+1 ∣ (2:ℕ)^((4*t)*m)+1 := by
    simpa only [one_pow,pow_mul] using
      hm.nat_add_dvd_pow_add_pow (2^(4*t)) 1
  have hmod : (2:ℕ)^((4*t)*m)%q = 1 := by
    rw [show (4*t)*m = (4*m)*t by ring, pow_mul, Nat.pow_mod, hcert, one_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hz := Nat.mod_eq_zero_of_dvd (hd.trans hlift)
  rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < q),
    Nat.mod_eq_of_lt (by omega : 1+1 < q)] at hz
  omega

def badCandidates : Finset ℕ :=
  {11,23,29,41,47,59,83,113,149,167,191}

theorem bad_candidate_not_two_source {q a : ℕ}
    (hq : q ∈ badCandidates) (ha : 4 ∣ a) :
    ¬ q ∣ 2^a+1 := by
  simp only [badCandidates, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_seed_of_four_dvd (m:=5) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=11) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=7) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=5) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=23) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=29) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=41) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=7) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=37) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=83) (by decide) (by decide) (by decide +kernel) ha
  · exact no_seed_of_four_dvd (m:=95) (by decide) (by decide) (by decide +kernel) ha

/-- If the analytic classification of the bad primes has been proved,
then a positive exponent in this branch cannot be divisible by four.
The classification is an explicit hypothesis, not a new axiom. -/
theorem not_four_dvd_of_bad_classification {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) =
      2^(a+1)*5^e*∏ p ∈ P,p)
    (hclass : ∀ q ∈ P, q % 3 = 2 → q ∈ badCandidates) :
    ¬ 4 ∣ a := by
  intro hfour
  obtain ⟨t, ht⟩ := hfour
  have hmod3 : (2^a+1)%3 = 2 := by
    rw [ht, Nat.add_mod, pow_mul, Nat.pow_mod,
      show (2:ℕ)^4%3 = 1 by decide, one_pow]
    simp
  obtain ⟨q,hq,hd,hq3⟩ := FiveExponent.prime_mod_three _ hmod3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : (2:ℕ)^a%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 ha.ne')
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hpow] at hz
    norm_num at hz
  have hq5 : q ≠ 5 := by
    rintro rfl
    have hpow : (2:ℕ)^a%5 = 1 := by
      rw [ht, pow_mul, Nat.pow_mod, show (2:ℕ)^4%5 = 1 by decide, one_pow]
      decide
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hpow] at hz
    norm_num at hz
  have heq : (2^a+1)*((1+5^e)*(∏ p ∈ P,(p+1))) =
      2^(a+1)*5^e*∏ p ∈ P,p := by simpa only [mul_assoc] using E
  have hmem := (FiveSupport.simple_prime hP hq hq2 hq5 heq hd).1
  exact bad_candidate_not_two_source (hclass q hmem hq3) hfour

theorem two_mod_four_of_bad_classification {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) =
      2^(a+1)*5^e*∏ p ∈ P,p)
    (hbad : ∃ p ∈ P, p%3=2)
    (hclass : ∀ q ∈ P,q%3=2 → q∈badCandidates) :
    a%4=2 := by
  obtain ⟨p,hp,hpm⟩ := hbad
  have hne : ¬ Odd a := fun ho => odd_a_no_bad_support hP E ho hp hpm
  have heven : Even a := (Nat.even_or_odd a).resolve_right hne
  obtain ⟨k,hk⟩ := heven
  have h4 := not_four_dvd_of_bad_classification ha hP E hclass
  omega

#print axioms odd_a_no_bad_support
#print axioms no_seed_of_four_dvd
#print axioms bad_candidate_not_two_source
#print axioms not_four_dvd_of_bad_classification
#print axioms two_mod_four_of_bad_classification
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.EvenLayerOne
