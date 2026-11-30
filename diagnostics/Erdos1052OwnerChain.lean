import Mathlib

namespace Erdos1052OwnerChain

theorem multiplier_tail_mono (p c d : ℚ) (hp : 1 < p)
    (hc : 2 ≤ c) (hcd : c ≤ d) :
    d*p/(d*p-2) ≤ c*p/(c*p-2) := by
  have hp0 : 0 < p := by linarith
  have hc0 : 0 < c*p-2 := by
    nlinarith [mul_nonneg (show 0 ≤ c-2 by linarith) (show 0 ≤ p-1 by linarith)]
  have hd0 : 0 < d*p-2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcd) hp0.le]
  apply (div_le_div_iff₀ hd0 hc0).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hcd) hp0.le]

theorem multiplier_mod_three (p s c : ℕ) (hp : p % 3 = 1)
    (hs : s % 3 = 1) (h : c*p = s+1) : c % 3 = 2 := by
  have hh := congrArg (fun x : ℕ => x % 3) h
  rw [Nat.mul_mod, hp, mul_one, Nat.mod_mod, Nat.add_mod, hs] at hh
  norm_num at hh
  exact hh

#print axioms multiplier_tail_mono
#print axioms multiplier_mod_three
end Erdos1052OwnerChain
