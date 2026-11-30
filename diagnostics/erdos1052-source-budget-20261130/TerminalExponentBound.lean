/-
SPDX-License-Identifier: Apache-2.0
Research development, 2026-11-30. Adaptations and credits are documented below.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# A quadratic lower bound for the exponent of a terminal five-source divisor

The proof is elementary and does not assume that the divisor is prime.
If `p = 2 * 5^(2*k) - 1` and `p` divides `5^e + 1`, divide `e` by `2*k`.
Writing the quotient and remainder as `t,r`, reduction modulo `p` gives
`p ∣ 2^t + 5^r`.  The alternative `t ≤ 4*k` makes this positive integer
strictly smaller than `p`.

The terminal-divisor idea is related to PR #108564 and the repeated-257
terminal estimate in PR #72397 of lefttosolve2/open-math-agents.
-/

namespace Erdos1052TerminalExponent

theorem terminal_exponent_lower_bound {k e p : ℕ} (hk : 1 ≤ k)
    (hp : p = 2 * 5 ^ (2 * k) - 1) (hd : p ∣ 5 ^ e + 1) :
    8 * k ^ 2 + 2 * k ≤ e := by
  let t := e / (2 * k)
  let r := e % (2 * k)
  have hdivisor : 0 < 2 * k := by omega
  have he : e = (2 * k) * t + r := (Nat.div_add_mod e (2 * k)).symm
  have hr : r < 2 * k := Nat.mod_lt e hdivisor
  have hfive : 0 < 5 ^ (2 * k) := Nat.pow_pos (by decide)
  have hsucc : p + 1 = 2 * 5 ^ (2 * k) := by omega
  have hbase : 2 * 5 ^ (2 * k) ≡ 1 [MOD p] := by
    rw [← hsucc]
    simp [Nat.ModEq]
  have hscaled : 2 ^ t * 5 ^ e ≡ 5 ^ r [MOD p] := by
    have h := (hbase.pow t).mul_right (5 ^ r)
    simpa only [he, pow_add, pow_mul, mul_pow, one_pow, one_mul,
      mul_assoc] using h
  have hzero : 2 ^ t * (5 ^ e + 1) ≡ 0 [MOD p] := by
    simpa only [mul_zero] using hd.modEq_zero_nat.mul_left (2 ^ t)
  have hreduced : p ∣ 2 ^ t + 5 ^ r := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h := hscaled.add_right (2 ^ t)
    have h' : 2 ^ t * (5 ^ e + 1) ≡ 5 ^ r + 2 ^ t [MOD p] := by
      simpa only [mul_add, mul_one] using h
    simpa only [add_comm] using h'.symm.trans hzero
  have ht : 4 * k < t := by
    by_contra hn
    have ht' : t ≤ 4 * k := by omega
    have hpow : 2 ^ t < 5 ^ (2 * k) := by
      calc
        2 ^ t ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) ht'
        _ = 16 ^ k := by rw [pow_mul]; rfl
        _ < 25 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 5 ^ (2 * k) := by rw [pow_mul]; rfl
    have hrem : 5 ^ r < 5 ^ (2 * k) := Nat.pow_lt_pow_right (by decide) hr
    have hpositive : 0 < 2 ^ t + 5 ^ r :=
      Nat.add_pos_left (Nat.pow_pos (by decide : 0 < 2)) _
    have hlarge : p ≤ 2 ^ t + 5 ^ r := Nat.le_of_dvd hpositive hreduced
    omega
  calc
    8 * k ^ 2 + 2 * k = (2 * k) * (4 * k + 1) := by ring
    _ ≤ (2 * k) * t := Nat.mul_le_mul_left _ (by omega)
    _ ≤ e := Nat.mul_div_le e (2 * k)

/-- An equivalent square bound that avoids introducing a real square root. -/
theorem terminal_parameter_square_bound {k e p : ℕ} (hk : 1 ≤ k)
    (hp : p = 2 * 5 ^ (2 * k) - 1) (hd : p ∣ 5 ^ e + 1) :
    (8 * k + 1) ^ 2 ≤ 8 * e + 1 := by
  have h := terminal_exponent_lower_bound hk hp hd
  calc
    (8 * k + 1) ^ 2 = 8 * (8 * k ^ 2 + 2 * k) + 1 := by ring
    _ ≤ 8 * e + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 8 h) 1

#print axioms terminal_exponent_lower_bound
#print axioms terminal_parameter_square_bound

end Erdos1052TerminalExponent
