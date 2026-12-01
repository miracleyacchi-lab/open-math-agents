/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An infinite arithmetic family with a four-step nonprime obstruction

For x = 480*z + 32, the value 2*x^2 + 2*x + 1 has the exact successor
identities proved below. All four successive ordinary factors are odd and
prime to 5; the fourth is composite because it is a multiple of 3 larger
than 3. Every x = 2^m with m >= 5 and m = 1 mod 4 belongs to this family.

Scope: these are arithmetic identities and divisibility/primality facts.
This file does not formalize a successor forest, a fork, a collision-free
component, the leaf-count classification, or the full Erdős 1052 H2 bound.
To infer a fork or a collision, a separate graph argument must show that a
composite factor prime to 10 cannot be traversed as one ordinary prime.
-/

namespace Erdos1052FourStepFork

def x (z : ℕ) : ℕ := 480 * z + 32
def p0 (z : ℕ) : ℕ := 460800 * z^2 + 62400 * z + 2113
def p1 (z : ℕ) : ℕ := 230400 * z^2 + 31200 * z + 1057
def p2 (z : ℕ) : ℕ := 115200 * z^2 + 15600 * z + 529
def p3 (z : ℕ) : ℕ := 11520 * z^2 + 1560 * z + 53
def p4 (z : ℕ) : ℕ := 5760 * z^2 + 780 * z + 27

theorem p0_source (z : ℕ) : p0 z = 2 * (x z)^2 + 2 * x z + 1 := by
  dsimp [p0, x]
  ring

theorem successor_identities (z : ℕ) :
    p0 z + 1 = 2 * p1 z ∧
    p1 z + 1 = 2 * p2 z ∧
    p2 z + 1 = 10 * p3 z ∧
    p3 z + 1 = 2 * p4 z := by
  dsimp [p0, p1, p2, p3, p4]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem p0_as_double (z : ℕ) : p0 z = 2 * p1 z - 1 := by
  have h := (successor_identities z).1
  omega

theorem all_four_odd (z : ℕ) :
    Odd (p1 z) ∧ Odd (p2 z) ∧ Odd (p3 z) ∧ Odd (p4 z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨115200 * z^2 + 15600 * z + 528, ?_⟩
    dsimp [p1]
    ring
  · refine ⟨57600 * z^2 + 7800 * z + 264, ?_⟩
    dsimp [p2]
    ring
  · refine ⟨5760 * z^2 + 780 * z + 26, ?_⟩
    dsimp [p3]
    ring
  · refine ⟨2880 * z^2 + 390 * z + 13, ?_⟩
    dsimp [p4]
    ring

theorem residues_mod_five (z : ℕ) :
    p1 z % 5 = 2 ∧ p2 z % 5 = 4 ∧
    p3 z % 5 = 3 ∧ p4 z % 5 = 2 := by
  norm_num [p1, p2, p3, p4, Nat.add_mod, Nat.mul_mod]

theorem all_four_not_dvd_five (z : ℕ) :
    ¬ 5 ∣ p1 z ∧ ¬ 5 ∣ p2 z ∧ ¬ 5 ∣ p3 z ∧ ¬ 5 ∣ p4 z := by
  obtain ⟨h1, h2, h3, h4⟩ := residues_mod_five z
  simp only [Nat.dvd_iff_mod_eq_zero, h1, h2, h3, h4]
  norm_num

theorem p4_factorization (z : ℕ) :
    p4 z = 3 * (1920 * z^2 + 260 * z + 9) := by
  dsimp [p4]
  ring

theorem p4_gt_three (z : ℕ) : 3 < p4 z := by
  dsimp [p4]
  omega

theorem three_dvd_p4 (z : ℕ) : 3 ∣ p4 z :=
  ⟨1920 * z^2 + 260 * z + 9, p4_factorization z⟩

theorem p4_not_prime (z : ℕ) : ¬ (p4 z).Prime := by
  intro hp
  have h := (Nat.dvd_prime hp).mp (three_dvd_p4 z)
  have hgt := p4_gt_three z
  rcases h with h | h <;> omega

theorem not_all_stages_prime (z : ℕ) :
    ¬ ((p1 z).Prime ∧ (p2 z).Prime ∧ (p3 z).Prime ∧ (p4 z).Prime) := by
  intro h
  exact p4_not_prime z h.2.2.2

theorem sixteen_pow_mod_fifteen (n : ℕ) : 16^n % 15 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]

theorem sixteen_pow_param (n : ℕ) : ∃ z : ℕ, 16^n = 15*z + 1 := by
  refine ⟨16^n / 15, ?_⟩
  have h := Nat.mod_add_div (16^n) 15
  rw [sixteen_pow_mod_fifteen n] at h
  omega

theorem power_four_n_add_five (n : ℕ) :
    ∃ z : ℕ, 2^(4*n+5) = x z := by
  obtain ⟨z, hz⟩ := sixteen_pow_param n
  refine ⟨z, ?_⟩
  rw [pow_add, pow_mul]
  norm_num
  rw [hz]
  dsimp [x]
  ring

theorem power_four_k_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ z : ℕ, 2^(4*k+1) = x z := by
  have he : 4*k+1 = 4*(k-1)+5 := by omega
  rw [he]
  exact power_four_n_add_five (k-1)

theorem power_parameter {m : ℕ} (hm : 5 ≤ m) (hmod : m % 4 = 1) :
    ∃ z : ℕ, 2^m = x z := by
  have h := Nat.mod_add_div m 4
  rw [hmod] at h
  have hk : 1 ≤ m / 4 := by omega
  have he : m = 4 * (m / 4) + 1 := by omega
  rw [he]
  exact power_four_k_add_one hk

/-- A power-parameterized arithmetic obstruction. No forest hypothesis is
hidden in the statement: a separate structural lemma is needed to conclude
a fork or a collision in a complete ordinary-prime successor forest. -/
theorem power_four_step_obstruction {m : ℕ} (hm : 5 ≤ m) (hmod : m % 4 = 1) :
    ∃ z : ℕ,
      2^m = x z ∧
      2 * (2^m)^2 + 2 * 2^m + 1 = p0 z ∧
      (p0 z + 1 = 2*p1 z ∧ p1 z + 1 = 2*p2 z ∧
        p2 z + 1 = 10*p3 z ∧ p3 z + 1 = 2*p4 z) ∧
      (Odd (p1 z) ∧ Odd (p2 z) ∧ Odd (p3 z) ∧ Odd (p4 z)) ∧
      (¬ 5 ∣ p1 z ∧ ¬ 5 ∣ p2 z ∧ ¬ 5 ∣ p3 z ∧ ¬ 5 ∣ p4 z) ∧
      ¬ (p4 z).Prime := by
  obtain ⟨z, hz⟩ := power_parameter hm hmod
  refine ⟨z, hz, ?_, successor_identities z, all_four_odd z,
    all_four_not_dvd_five z, p4_not_prime z⟩
  rw [hz]
  exact (p0_source z).symm

#print axioms p0_source
#print axioms successor_identities
#print axioms p0_as_double
#print axioms all_four_odd
#print axioms residues_mod_five
#print axioms all_four_not_dvd_five
#print axioms p4_factorization
#print axioms p4_gt_three
#print axioms three_dvd_p4
#print axioms p4_not_prime
#print axioms not_all_stages_prime
#print axioms sixteen_pow_mod_fifteen
#print axioms sixteen_pow_param
#print axioms power_four_n_add_five
#print axioms power_four_k_add_one
#print axioms power_parameter
#print axioms power_four_step_obstruction

end Erdos1052FourStepFork

