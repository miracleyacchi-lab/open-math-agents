import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos1052Phase3

theorem source_prime_mod_eight {a p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 4 ∣ a)
    (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := ha
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hfour : ((2 : ZMod p) ^ k) ^ 4 = -1 := by
    have hpow : ((2 : ZMod p) ^ k) ^ 4 + 1 = 0 := by
      calc
        ((2 : ZMod p)^k)^4 + 1 = (2 : ZMod p)^a + 1 := by
          rw [← pow_mul, hk, Nat.mul_comm k 4]
        _ = 0 := by simpa using hcast
    exact eq_neg_of_add_eq_zero_left hpow
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  have hminus : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hz : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
           _ = -1 + 1 := by rw [h]
           _ = 0 := neg_add_cancel _
    exact htwo hz
  have hn : ¬ ((2 : ZMod p)^k)^(2^2 : ℕ) = 1 := by
    norm_num only [show (2^2 : ℕ)=4 by norm_num]
    rw [hfour]
    exact hminus
  have hy : ((2 : ZMod p)^k)^(2^(2+1) : ℕ) = 1 := by
    norm_num only [show (2^(2+1) : ℕ)=8 by norm_num]
    calc
      ((2 : ZMod p)^k)^8 = (((2 : ZMod p)^k)^4)^2 := by rw [show (8 : ℕ) = 4*2 by decide, pow_mul]
      _ = 1 := by rw [hfour]; norm_num
  have hord : orderOf ((2 : ZMod p)^k) = 8 := by
    simpa using (orderOf_eq_prime_pow (p:=2) (n:=2) hn hy)
  have hd8 : 8 ∣ p-1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ htwo)
  have hpge := hp.two_le
  omega

#print axioms source_prime_mod_eight

end Erdos1052Phase3
