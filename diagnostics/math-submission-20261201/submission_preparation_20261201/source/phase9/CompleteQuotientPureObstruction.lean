/- SPDX-License-Identifier: Apache-2.0 -/
import CompletePureFiveObstruction

/-!
# A complete quotient cannot have a pure multiplier-2 tail

The quotient is given by its exact multiplication identity. The theorem
requires only an odd exponent p > 1, not primality of p or of Q. The
second identity is the precise arithmetic consequence of a pure chain
ending at a Mersenne leaf, with the terminal exponent reduced by one.
-/

namespace Erdos1052Phase5.PureFiveChain

open Erdos1052Phase4.PureFiveChain

/-- Subtracting one from the complete quotient produces the exact pure
equation, with every natural-number subtraction justified. -/
theorem equation_of_complete_quotient {b p Q h R : ℕ}
    (hp : 1 ≤ p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1)
    (hpure : Q-1 = 2^h*(2^R-1)) :
    PureEquation b h R (b*(p-1)) := by
  have hQ : 1 ≤ Q := by
    by_contra h
    have hQ0 : Q = 0 := by omega
    rw [hQ0, zero_mul] at hquot
    exact Nat.succ_ne_zero _ hquot.symm
  have hexp : b*p = b+b*(p-1) := by
    have hp' : p = (p-1)+1 := by omega
    calc
      b*p = b*((p-1)+1) := congrArg (fun x => b*x) hp'
      _ = b+b*(p-1) := by ring
  have hpow : 5^(b*p) = 5^b*5^(b*(p-1)) := by rw [hexp, pow_add]
  have hQsub : (Q-1)+1 = Q := Nat.sub_add_cancel hQ
  have hPsub : (5^(b*(p-1))-1)+1 = 5^(b*(p-1)) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hsubtract : (Q-1)*(5^b+1) = 5^b*(5^(b*(p-1))-1) := by
    rw [hpow] at hquot
    nlinarith [congrArg (fun x => x*(5^b+1)) hQsub,
      congrArg (fun x => 5^b*x) hPsub]
  unfold PureEquation
  rw [hpure] at hsubtract
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hsubtract

/-- All-exponent arithmetic exclusion for the exact complete quotient.
Neither exponent primality nor quotient primality is needed. -/
theorem no_complete_quotient_pure_tail {b p Q h R : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hpodd : Odd p) (hp : 1 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1) :
    Q-1 ≠ 2^h*(2^R-1) := by
  intro hpure
  have hbpos : 0 < b := by omega
  have hN : 0 < b*(p-1) := Nat.mul_pos hbpos (Nat.sub_pos_of_lt hp)
  have hNeven : Even (b*(p-1)) := (Nat.Odd.sub_odd hpodd odd_one).mul_left b
  exact no_pure_equation hb hNeven hN
    (equation_of_complete_quotient (by omega) hquot hpure)

#print axioms equation_of_complete_quotient
#print axioms no_complete_quotient_pure_tail

end Erdos1052Phase5.PureFiveChain
