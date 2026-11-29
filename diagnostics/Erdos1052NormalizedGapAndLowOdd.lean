import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Exact dyadic abundance-gap identity and two additional odd-a exclusions

The *mathematical* normalized five-factor ratio
  (1+5^(-e)) ∏(1+1/p) = 2-2/(2^a+1)
under the original unitary-perfect identity suggests a uniform-gap
criterion equivalent to an upper bound on a=v₂(n). This standalone
Lean file formalizes its pure rational exponent inequality, alongside
explicit a=19 and a=25 obstructions. The latter use the original
published parent balance, not a changed version of H2.

These are independent AUXILIARY LEAN CANDIDATES pending actual pinned
kernel compilation. They do not prove a uniform gap or the H2 theorem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace NormalizedGap

/-- Exact algebraic gap of the normalized dyadic abundance ratio. -/
theorem dyadic_normalized_gap_identity (a : ℕ) :
    (2:ℚ) - ((2:ℚ)^(a+1))/((2:ℚ)^a+1)
      = (2:ℚ)/((2:ℚ)^a+1) := by
  have hden : (2:ℚ)^a+1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hden]
  ring

/-- A UNIFORMLY positive normalized gap would bound the dyadic
power explicitly. The gap premise is the unresolved research task. -/
theorem dyadic_power_bounded_of_normalized_gap
    (a : ℕ) (delta : ℚ)
    (hdelta : 0 < delta)
    (hgap : ((2:ℚ)^(a+1))/((2:ℚ)^a+1) ≤ 2-delta) :
    (2:ℚ)^a ≤ 2/delta-1 := by
  have hden : (0:ℚ) < (2:ℚ)^a+1 := by positivity
  have hi := dyadic_normalized_gap_identity a
  have hg : delta ≤ (2:ℚ)/((2:ℚ)^a+1) := by linarith
  have hm : delta*((2:ℚ)^a+1) ≤ 2 :=
    (le_div_iff₀ hden).mp hg
  have hbound : ((2:ℚ)^a+1) ≤ 2/delta := by
    apply (le_div_iff₀ hdelta).mpr
    simpa only [mul_comm] using hm
  linarith

private theorem three_divides_two_pow_add_one
    {a : ℕ} (ha : Odd a) : 3 ∣ 2^a+1 := by
  have h := ha.nat_add_dvd_pow_add_pow 1 2
  have h3 : 3 ∣ 1+2 := by decide
  have h3' : 3 ∣ 1+2^a := h3.trans (by simpa only [one_pow] using h)
  simpa only [Nat.add_comm] using h3'

/-- Previously owner-accepted odd-a support residue obstruction,
repeated as a standalone helper in this isolated proof module. -/
theorem no_bad_simple_prime_when_two_exponent_odd
    {a e : ℕ} {P : Finset ℕ}
    (ha : Odd a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ P) : p%3 ≠ 2 := by
  intro hbad
  have h3p : 3 ∣ p+1 :=
    Nat.dvd_of_mod_eq_zero (by omega)
  have h3prod : 3 ∣ ∏ x ∈ P, (x+1) :=
    h3p.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp)
  have h9src :
      9 ∣ (2^a+1)*(∏ x ∈ P, (x+1)) := by
    have h : (3:ℕ)*3 ∣ (2^a+1)*(∏ x ∈ P, (x+1)) :=
      mul_dvd_mul (three_divides_two_pow_add_one ha) h3prod
    simpa only [show (3:ℕ)*3=9 by decide] using h
  have h9all :
      9 ∣ (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      h9src.mul_right (1+5^e)
  exact (FiveSupport.no_nine (fun x hx => (hP x hx).1)
    E) h9all

/-- A=2^19+1=3*174763 forces the prime chain
174763 -> 43691 -> 3, duplicating the source prime 3.
No parity hypothesis on e is used. -/
theorem no_two_exponent_nineteen
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (ha : a=19) : False := by
  have hpdiv : 174763 ∣ 2^a+1 := by
    rw [ha]
    norm_num
  have hEsource :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have hpP : 174763 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1)
      (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      (by norm_num) (by decide) (by decide)
      hEsource hpdiv).1
  have hqdiv : 43691 ∣ ∏ x ∈ P, (x+1) :=
    (show 43691 ∣ 174763+1 by decide).trans
      (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hpP)
  have hEprod :
      (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hqP : 43691 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=∏ x ∈ P, (x+1))
      (G:=(2^a+1)*(1+5^e)) (P:=P)
      (fun x hx => (hP x hx).1)
      (by norm_num) (by decide) (by decide)
      hEprod hqdiv).1
  have hodd : Odd a := by rw [ha]; decide
  exact (no_bad_simple_prime_when_two_exponent_odd
    hodd hP E hqP) (by decide)

/-- 11|2^25+1 but 11=2 (mod 3). With odd a the
same source contains 3, and 3 also divides 11+1. -/
theorem no_two_exponent_twentyfive
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (ha : a=25) : False := by
  have hdiv : 11 ∣ 2^a+1 := by rw [ha]; norm_num
  have hEq :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have h11 : 11 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      (by decide) (by decide) (by decide) hEq hdiv).1
  have hodd : Odd a := by rw [ha]; decide
  exact (no_bad_simple_prime_when_two_exponent_odd
    hodd hP E h11) (by decide)


/-- The 19-chain obstruction is hereditary to EVERY odd multiple
of the exponent 19, independently of the parity of e. -/
theorem no_odd_multiple_two_exponent_nineteen
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) :
    a ≠ 19*t := by
  intro ha
  have hlift : 2^19+1 ∣ 2^(19*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^19) 1
  have hpdiv : 174763 ∣ 2^a+1 := by
    rw [ha]
    exact (show 174763 ∣ 2^19+1 by norm_num).trans hlift
  have hEsource :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have hpP : 174763 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1)
      (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      (by norm_num) (by decide) (by decide)
      hEsource hpdiv).1
  have hqdiv : 43691 ∣ ∏ x ∈ P, (x+1) :=
    (show 43691 ∣ 174763+1 by decide).trans
      (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hpP)
  have hEprod :
      (∏ x ∈ P, (x+1))*((2^a+1)*(1+5^e)) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using E
  have hqP : 43691 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=∏ x ∈ P, (x+1))
      (G:=(2^a+1)*(1+5^e)) (P:=P)
      (fun x hx => (hP x hx).1)
      (by norm_num) (by decide) (by decide)
      hEprod hqdiv).1
  have hodd : Odd a := by
    obtain ⟨k,hk⟩ := ht
    rw [ha,hk]
    refine ⟨19*k+9, ?_⟩
    omega
  exact (no_bad_simple_prime_when_two_exponent_odd
    hodd hP E hqP) (by decide)

/-- 11 is a bad-mod-3 prime dividing 2^25+1. Its presence
rules out EVERY odd multiple a=25*t, independent of e. -/
theorem no_odd_multiple_two_exponent_twentyfive
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ x ∈ P, (x+1)) =
      2^(a+1)*5^e*∏ x ∈ P, x)
    (t : ℕ) (ht : Odd t) :
    a ≠ 25*t := by
  intro ha
  have hlift : 2^25+1 ∣ 2^(25*t)+1 := by
    simpa only [one_pow,pow_mul] using
      ht.nat_add_dvd_pow_add_pow (2^25) 1
  have hdiv : 11 ∣ 2^a+1 := by
    rw [ha]
    exact (show 11 ∣ 2^25+1 by norm_num).trans hlift
  have hEq :
      (2^a+1)*((1+5^e)*(∏ x ∈ P, (x+1))) =
        2^(a+1)*5^e*∏ x ∈ P, x := by
    simpa only [mul_assoc] using E
  have h11 : 11 ∈ P :=
    (FiveSupport.simple_prime (a:=a) (e:=e)
      (F:=2^a+1) (G:=(1+5^e)*(∏ x ∈ P, (x+1))) (P:=P)
      (fun x hx => (hP x hx).1)
      (by decide) (by decide) (by decide) hEq hdiv).1
  have hodd : Odd a := by
    obtain ⟨k,hk⟩ := ht
    rw [ha,hk]
    refine ⟨25*k+12, ?_⟩
    omega
  exact (no_bad_simple_prime_when_two_exponent_odd
    hodd hP E h11) (by decide)

#print axioms no_odd_multiple_two_exponent_nineteen
#print axioms no_odd_multiple_two_exponent_twentyfive

#print axioms dyadic_normalized_gap_identity
#print axioms dyadic_power_bounded_of_normalized_gap
#print axioms no_bad_simple_prime_when_two_exponent_odd
#print axioms no_two_exponent_nineteen
#print axioms no_two_exponent_twentyfive

end NormalizedGap
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
