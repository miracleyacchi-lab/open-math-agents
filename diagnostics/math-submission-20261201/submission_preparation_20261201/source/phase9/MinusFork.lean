/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A bounded-depth arithmetic obstruction for the minus family

For m >= 4 divisible by 4, the ordinary dyadic sequence
q_j = ((2^m)^2 - 2^m) / 2^j + 1 reaches a nonprime term by j <= 5.
Every term through that index is odd and not divisible by 5, and its
successor identity is q_j + 1 = 2*q_(j+1).

The proof treats m mod 20 in {4,8,12,16} by divisibility by 11, and
5 | m by the cyclotomic factorization at q_0.

Only arithmetic is formalized. A structural argument is still required to
deduce a fork or a collision in a complete prime-successor component.
No assertion of the full Erdős 1052 H2 bound is made.
-/

namespace Erdos1052MinusFork

def q (x j : ℕ) : ℕ := (x^2 - x) / 2^j + 1

theorem q_of_balance {x j Q : ℕ} (hQ : 1 ≤ Q)
    (h : 2^j * Q + x = x^2 + 2^j) : q x j = Q := by
  have hd : 0 < 2^j := Nat.two_pow_pos j
  have hmul : 2^j * (Q-1) + 2^j = 2^j * Q := by
    calc
      _ = 2^j * ((Q-1)+1) := by ring
      _ = 2^j * Q := by rw [Nat.sub_add_cancel hQ]
  have hsub : x^2 - x = 2^j * (Q-1) := by omega
  rw [q, hsub, Nat.mul_div_right _ hd]
  omega

def c4 (u : ℕ) : ℕ := 1408*u^2 + 248*u + 11
def c8 (u : ℕ) : ℕ := 45056*u^2 + 8176*u + 371
def c12 (u : ℕ) : ℕ := 5767168*u^2 + 1048448*u + 47651
def c16 (u : ℕ) : ℕ := 2952790016*u^2 + 536866816*u + 24402851

theorem residue_polynomials (u : ℕ) :
    q (16*(11*u+1)) 1 = 11*c4 u ∧
    q (256*(11*u+1)) 4 = 11*c8 u ∧
    q (4096*(11*u+1)) 5 = 11*c12 u ∧
    q (65536*(11*u+1)) 4 = 11*c16 u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply q_of_balance
    · dsimp [c4]; omega
    · dsimp [c4]; ring
  · apply q_of_balance
    · dsimp [c8]; omega
    · dsimp [c8]; ring
  · apply q_of_balance
    · dsimp [c12]; omega
    · dsimp [c12]; ring
  · apply q_of_balance
    · dsimp [c16]; omega
    · dsimp [c16]; ring

theorem residue_cofactors_gt_one (u : ℕ) :
    1 < c4 u ∧ 1 < c8 u ∧ 1 < c12 u ∧ 1 < c16 u := by
  dsimp [c4, c8, c12, c16]
  omega

theorem residue_nonprimes (u : ℕ) :
    ¬ (q (16*(11*u+1)) 1).Prime ∧
    ¬ (q (256*(11*u+1)) 4).Prime ∧
    ¬ (q (4096*(11*u+1)) 5).Prime ∧
    ¬ (q (65536*(11*u+1)) 4).Prime := by
  obtain ⟨e4, e8, e12, e16⟩ := residue_polynomials u
  obtain ⟨h4, h8, h12, h16⟩ := residue_cofactors_gt_one u
  rw [e4, e8, e12, e16]
  exact ⟨Nat.not_prime_mul (by decide) (by omega),
    Nat.not_prime_mul (by decide) (by omega),
    Nat.not_prime_mul (by decide) (by omega),
    Nat.not_prime_mul (by decide) (by omega)⟩

theorem power_twenty_parameter (k : ℕ) :
    ∃ u : ℕ, 2^(20*k) = 11*u+1 := by
  have hmod : 2^(20*k) % 11 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  refine ⟨2^(20*k) / 11, ?_⟩
  have h := Nat.mod_add_div (2^(20*k)) 11
  omega

theorem nonmultiple_five_cover {m : ℕ}
    (hfour : m % 4 = 0) (hfive : ¬ 5 ∣ m) :
    ∃ j : ℕ, j ≤ 5 ∧ j < m ∧ ¬ (q (2^m) j).Prime := by
  have hnot : m % 5 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hfive
  have hcases : m % 20 = 4 ∨ m % 20 = 8 ∨
      m % 20 = 12 ∨ m % 20 = 16 := by omega
  obtain ⟨u, hu⟩ := power_twenty_parameter (m/20)
  obtain ⟨n4, n8, n12, n16⟩ := residue_nonprimes u
  have hdiv := Nat.mod_add_div m 20
  rcases hcases with h4 | h8 | h12 | h16
  · have hm : m = 20*(m/20)+4 := by omega
    have hx : 2^m = 16*(11*u+1) := by
      rw [hm, pow_add, hu]
      norm_num
      ring
    refine ⟨1, by omega, by omega, ?_⟩
    rw [hx]; exact n4
  · have hm : m = 20*(m/20)+8 := by omega
    have hx : 2^m = 256*(11*u+1) := by
      rw [hm, pow_add, hu]
      norm_num
      ring
    refine ⟨4, by omega, by omega, ?_⟩
    rw [hx]; exact n8
  · have hm : m = 20*(m/20)+12 := by omega
    have hx : 2^m = 4096*(11*u+1) := by
      rw [hm, pow_add, hu]
      norm_num
      ring
    refine ⟨5, by omega, by omega, ?_⟩
    rw [hx]; exact n12
  · have hm : m = 20*(m/20)+16 := by omega
    have hx : 2^m = 65536*(11*u+1) := by
      rw [hm, pow_add, hu]
      norm_num
      ring
    refine ⟨4, by omega, by omega, ?_⟩
    rw [hx]; exact n16

def factorA (u : ℕ) : ℕ := u^2+3*u+3
def factorB (u : ℕ) : ℕ :=
  u^8+17*u^7+126*u^6+531*u^5+1389*u^4+2303*u^3+2354*u^2+1349*u+331

/-- The usual cyclotomic factors after substituting y=u+2, so every
coefficient is positive and natural-number subtraction is unnecessary. -/
theorem fifth_power_factorization (u : ℕ) :
    ((u+2)^5)^2 + 1 = (u+2)^5 + factorA u * factorB u := by
  dsimp [factorA, factorB]
  ring

theorem fifth_power_factors_gt_one (u : ℕ) :
    1 < factorA u ∧ 1 < factorB u := by
  dsimp [factorA, factorB]
  omega

theorem fifth_power_q_factorization (u : ℕ) :
    q ((u+2)^5) 0 = factorA u * factorB u := by
  obtain ⟨ha, hb⟩ := fifth_power_factors_gt_one u
  have hpos : 0 < factorA u * factorB u := Nat.mul_pos (by omega) (by omega)
  have h := fifth_power_factorization u
  dsimp [q]
  norm_num
  omega

theorem fifth_power_q_nonprime (u : ℕ) :
    ¬ (q ((u+2)^5) 0).Prime := by
  rw [fifth_power_q_factorization]
  obtain ⟨ha, hb⟩ := fifth_power_factors_gt_one u
  exact Nat.not_prime_mul (by omega) (by omega)

theorem multiple_five_cover {m : ℕ} (hm : 0 < m) (hfive : 5 ∣ m) :
    ¬ (q (2^m) 0).Prime := by
  obtain ⟨k, hk⟩ := hfive
  have hkpos : 0 < k := by omega
  have hy : 2 ≤ 2^k := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rw [hn, pow_succ]
    have hp := Nat.two_pow_pos n
    omega
  have he : 2^k = (2^k-2)+2 := by omega
  have hpower : 2^m = (2^k)^5 := by
    rw [hk, Nat.mul_comm 5 k, pow_mul]
  rw [hpower, he]
  exact fifth_power_q_nonprime (2^k-2)

theorem q_pow_formula {m j : ℕ} (hj : j ≤ m) :
    q (2^m) j = 2^(m-j)*(2^m-1)+1 := by
  have hdiff : (2^m)^2-2^m = 2^m*(2^m-1) := by
    rw [Nat.mul_sub_left_distrib, sq, mul_one]
  have hexp : 2^m = 2^j * 2^(m-j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [q, hdiff, hexp, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos j)]

theorem q_pow_odd {m j : ℕ} (hj : j < m) : Odd (q (2^m) j) := by
  have he : m-j = (m-j-1)+1 := by omega
  rw [q_pow_formula (by omega), he, pow_succ]
  refine ⟨2^(m-j-1)*(2^m-1), ?_⟩
  ring

theorem q_pow_gt_one {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    1 < q (2^m) j := by
  have hp : 1 < 2^m := Nat.one_lt_pow hm.ne' (by decide)
  have hsub : 0 < 2^m-1 := by omega
  have hprod := Nat.mul_pos (Nat.two_pow_pos (m-j)) hsub
  rw [q_pow_formula hj]
  omega

theorem q_successor {m j : ℕ} (hj : j+1 ≤ m) :
    q (2^m) j + 1 = 2 * q (2^m) (j+1) := by
  have he : m-j = (m-(j+1))+1 := by omega
  rw [q_pow_formula (by omega), q_pow_formula hj, he, pow_succ]
  ring

theorem q_pow_mod_five {m j : ℕ} (hfour : m % 4 = 0) (hj : j ≤ m) :
    q (2^m) j % 5 = 1 := by
  have hm : m = 4*(m/4) := by omega
  have hpow : 2^m % 5 = 1 := by
    rw [hm, pow_mul, Nat.pow_mod]
    norm_num
  have hp := Nat.two_pow_pos m
  have hsub : (2^m-1) % 5 = 0 := by omega
  rw [q_pow_formula hj, Nat.add_mod, Nat.mul_mod, hsub]
  norm_num

/-- A nonprime occurs by index 5, while every term through that index is
odd and not divisible by 5. The actual graph interpretation is separate. -/
theorem minus_family_obstruction {m : ℕ} (hm : 4 ≤ m) (hfour : m % 4 = 0) :
    ∃ j : ℕ, j ≤ 5 ∧ j < m ∧ ¬ (q (2^m) j).Prime ∧
      (∀ i ≤ j, Odd (q (2^m) i) ∧ ¬ 5 ∣ q (2^m) i) ∧
      (∀ i < j, q (2^m) i + 1 = 2*q (2^m) (i+1)) := by
  have hex : ∃ j : ℕ, j ≤ 5 ∧ j < m ∧ ¬ (q (2^m) j).Prime := by
    by_cases hfive : 5 ∣ m
    · exact ⟨0, by omega, by omega, multiple_five_cover (by omega) hfive⟩
    · exact nonmultiple_five_cover hfour hfive
  obtain ⟨j, hj5, hjm, hnp⟩ := hex
  refine ⟨j, hj5, hjm, hnp, ?_, ?_⟩
  · intro i hi
    refine ⟨q_pow_odd (by omega), ?_⟩
    have hmod := q_pow_mod_five hfour (show i ≤ m by omega)
    simp [Nat.dvd_iff_mod_eq_zero, hmod]
  · intro i hi
    exact q_successor (by omega)

#print axioms q_of_balance
#print axioms residue_polynomials
#print axioms residue_cofactors_gt_one
#print axioms residue_nonprimes
#print axioms power_twenty_parameter
#print axioms nonmultiple_five_cover
#print axioms fifth_power_factorization
#print axioms fifth_power_factors_gt_one
#print axioms fifth_power_q_factorization
#print axioms fifth_power_q_nonprime
#print axioms multiple_five_cover
#print axioms q_pow_formula
#print axioms q_pow_odd
#print axioms q_pow_gt_one
#print axioms q_successor
#print axioms q_pow_mod_five
#print axioms minus_family_obstruction

end Erdos1052MinusFork

