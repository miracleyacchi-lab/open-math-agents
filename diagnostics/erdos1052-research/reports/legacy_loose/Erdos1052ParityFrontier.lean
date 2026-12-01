import Mathlib

namespace Erdos1052ParityFrontier

-- Candidate lemmas. No Lean executable was available for kernel verification.
-- These do not assert the earlier mandatory support or the computational tree.
theorem parent_multiplier_mod_three (p q k : ℕ)
    (hp : p % 3 = 1) (hq : q % 3 = 1)
    (h : p + 1 = 2 * q * k) : k % 3 = 1 := by
  have hmod := congrArg (fun x : ℕ => x % 3) h
  simp only [Nat.add_mod p 1 3, hp, Nat.mul_mod (2*q) k 3,
    Nat.mul_mod 2 q 3, hq] at hmod
  have hk := Nat.mod_lt k (by decide : 0 < 3)
  omega

theorem two_pow_mod_three (u : ℕ) :
    2^u % 3 = if u % 2 = 0 then 1 else 2 := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [pow_succ, Nat.mul_mod (2^u) 2 3, ih]
    have hu := Nat.mod_lt u (by decide : 0 < 2)
    split <;> omega

theorem five_pow_mod_three (v : ℕ) :
    5^v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod (5^v) 5 3, ih]
    have hv := Nat.mod_lt v (by decide : 0 < 2)
    split <;> omega

theorem smooth_leaf_parity (p u v : ℕ) (hp : p % 3 = 1)
    (h : p + 1 = 2^u * 5^v) : (u + v) % 2 = 1 := by
  have hm := congrArg (fun x : ℕ => x % 3) h
  change (p + 1) % 3 = (2^u * 5^v) % 3 at hm
  rw [Nat.add_mod p 1 3, hp, Nat.mul_mod (2^u) (5^v) 3,
    two_pow_mod_three, five_pow_mod_three] at hm
  have hu := Nat.mod_lt u (by decide : 0 < 2)
  have hv := Nat.mod_lt v (by decide : 0 < 2)
  split at hm <;> split at hm <;> omega

theorem vtwo_ge_134_of_weight (a total : ℕ)
    (ha : a % 4 = 2) (hbalance : a + 1 = 1 + total)
    (hweight : 132 ≤ total) : 134 ≤ a := by omega

#print axioms parent_multiplier_mod_three
#print axioms two_pow_mod_three
#print axioms five_pow_mod_three
#print axioms smooth_leaf_parity
#print axioms vtwo_ge_134_of_weight
end Erdos1052ParityFrontier
