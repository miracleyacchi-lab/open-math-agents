import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace PrefixJump

/-- A composite immediate reverse successor forces the next multiplier to be at least four. -/
theorem reverse_jump {p q k : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hq3 : q % 3 = 1) (h : p+1 = 2*q*k)
    (hc : ¬ Nat.Prime (2*q-1)) : 8*q-1 ≤ p := by
  have htwo : (2*q)%3 = 2 := by
    rw [Nat.mul_mod, hq3]
    decide
  have hmod := congrArg (fun x : ℕ => x%3) h
  change (p+1)%3 = (2*q*k)%3 at hmod
  rw [Nat.add_mod, hp3, Nat.mul_mod (2*q) k 3, htwo] at hmod
  have hk : k%3 = 1 := by omega
  have hne : k ≠ 1 := by
    intro he
    have hh : p = 2*q-1 := by
      rw [he, mul_one] at h
      omega
    exact hc (hh ▸ hp)
  have hk4 : 4 ≤ k := by omega
  have hm := Nat.mul_le_mul_left (2*q) hk4
  have hm' : 8*q ≤ 2*q*k := by
    calc
      8*q = (2*q)*4 := by ring
      _ ≤ 2*q*k := hm
  omega

/-- The parent no-bad-prime lemma supplies the congruence needed for the jump. -/
theorem odd_balance_reverse_jump {a e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ r ∈ P,(r+1)) = 2^(a+1)*5^e*∏ r ∈ P,r)
    (he : Odd e) (hp : p ∈ P) (hpgt : 3 < p) (hq3 : q%3 = 1)
    (h : p+1 = 2*q*k) (hc : ¬ Nat.Prime (2*q-1)) : 8*q-1 ≤ p := by
  have hp0 : p%3 ≠ 0 := by
    intro hz
    have hd := Nat.dvd_of_mod_eq_zero hz
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp)).mp hd
    omega
  have hp2 := FiveSupport.no_bad_simple_odd hP E he hp
  exact reverse_jump (hP p hp) (by omega) hq3 h hc

/-- The elementary telescoping inequality for the reverse path. -/
theorem path_step (p r : ℚ) (hp : 1 < p) (hr : 2*p-1 ≤ r) :
    ((p+1)/p)*((r+1)/(r-1)) ≤ (p+1)/(p-1) := by
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p-1 := by linarith
  have hrr : 0 < r-1 := by linarith
  have hA : (r+1)*(p-1) ≤ p*(r-1) := by nlinarith
  have hB : (r+1)/(r-1) ≤ p/(p-1) := (div_le_div_iff₀ hrr hpp).2 hA
  calc
    _ ≤ ((p+1)/p)*(p/(p-1)) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (p+1)/(p-1) := by field_simp

#print axioms reverse_jump
#print axioms odd_balance_reverse_jump
#print axioms path_step
end PrefixJump
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
