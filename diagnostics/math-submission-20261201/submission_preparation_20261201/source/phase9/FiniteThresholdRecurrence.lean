/- SPDX-License-Identifier: Apache-2.0 -/
import ForestCharges
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Monotone.Basic

/-!
# The finite cutoff recurrence and its counting endpoint

This file proves the final finite pigeonhole step in the explicit
complexity bound. The graph-and-product cutoff forcing statement remains
an explicit hypothesis; it is not introduced as an axiom or disguised as
an already checked consequence of ExactData.
-/

namespace Erdos1052Phase7.FiniteThreshold

def chainCap (H : ℕ) : ℕ := H * 2^H

def denominatorCap (x : ℕ) : ℕ := x^x

def nextCutoff (L H : ℕ) : ℕ :=
  64*(L+1)*(denominatorCap (chainCap H))^2

def cutoff (L : ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => nextCutoff L (cutoff L i)

def exponentCap (L K : ℕ) : ℕ :=
  2*(chainCap (cutoff L (2*L+K)))^2+4

theorem chainCap_monotone : Monotone chainCap := by
  intro H J hHJ
  exact Nat.mul_le_mul hHJ (Nat.pow_le_pow_right (by decide) hHJ)

theorem self_le_chainCap (H : ℕ) : H ≤ chainCap H := by
  have hpow : 1 ≤ 2^H := Nat.one_le_pow H 2 (by decide)
  simpa [chainCap] using Nat.mul_le_mul_left H hpow

theorem nextCutoff_gt_chainCap (L : ℕ) {H : ℕ} (hH : 2 ≤ H) :
    chainCap H < nextCutoff L H := by
  have hc : 2 ≤ chainCap H := hH.trans (self_le_chainCap H)
  have hd : chainCap H ≤ denominatorCap (chainCap H) := by
    exact le_self_pow (by omega) (by omega)
  have hds : denominatorCap (chainCap H) ≤
      (denominatorCap (chainCap H))^2 := by
    exact le_self_pow (by omega) (by decide)
  have hpositive : 0 < (denominatorCap (chainCap H))^2 := by omega
  dsimp [nextCutoff]
  nlinarith

theorem cutoff_two_le (L i : ℕ) : 2 ≤ cutoff L i := by
  induction i with
  | zero => simp [cutoff]
  | succ i ih =>
    have hs := nextCutoff_gt_chainCap L ih
    have hc := self_le_chainCap (cutoff L i)
    simp only [cutoff]
    omega

theorem cutoff_strictMono (L : ℕ) : StrictMono (cutoff L) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hs := nextCutoff_gt_chainCap L (cutoff_two_le L i)
  have hc := self_le_chainCap (cutoff L i)
  simpa only [cutoff] using lt_of_le_of_lt hc hs

/-- One member of S in each of N+1 consecutive disjoint intervals
forces at least N+1 distinct members. Only finite choice is used. -/
theorem card_ge_of_interval_witnesses (S : Finset ℕ) (H : ℕ → ℕ)
    (N : ℕ) (hH : Monotone H)
    (hit : ∀ i ≤ N, ∃ q ∈ S, H i < q ∧ q ≤ H (i+1)) :
    N+1 ≤ S.card := by
  classical
  have hex (i : Fin (N+1)) : ∃ q ∈ S, H i < q ∧ q ≤ H (i+1) :=
    hit i (by omega)
  let f : Fin (N+1) → S := fun i =>
    ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).1⟩
  have hf (i : Fin (N+1)) : H i < (f i : ℕ) ∧ (f i : ℕ) ≤ H (i+1) :=
    (Classical.choose_spec (hex i)).2
  have hinj : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    have hvalue : (f i : ℕ) = (f j : ℕ) := congrArg Subtype.val heq
    have hi := hf i
    have hj := hf j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hm := hH (show (i:ℕ)+1 ≤ j by omega)
      omega
    · have hm := hH (show (j:ℕ)+1 ≤ i by omega)
      omega
  simpa using Fintype.card_le_of_injective f hinj

/-- Checked final inference for the explicit recurrence. The cutoff
forcing property is deliberately an explicit premise. -/
theorem exponent_le_cap_of_cutoff_forcing {S : Finset ℕ} {x L K : ℕ}
    (hcard : S.card ≤ 2*L+K)
    (hforce : ∀ H : ℕ, 2 ≤ H → 2*(chainCap H)^2+5 ≤ x →
      ∃ q ∈ S, H < q ∧ q ≤ nextCutoff L H) :
    x ≤ exponentCap L K := by
  by_contra hx
  have hx' : 2*(chainCap (cutoff L (2*L+K)))^2+5 ≤ x := by
    unfold exponentCap at hx
    omega
  have hcount : 2*L+K+1 ≤ S.card := by
    apply card_ge_of_interval_witnesses S (cutoff L) (2*L+K)
      (cutoff_strictMono L).monotone
    intro i hi
    have hHi := (cutoff_strictMono L).monotone hi
    have hCi := chainCap_monotone hHi
    have hCi2 := Nat.pow_le_pow_left hCi 2
    have hlarge : 2*(chainCap (cutoff L i))^2+5 ≤ x := by omega
    simpa only [cutoff] using hforce (cutoff L i) (cutoff_two_le L i) hlarge
  omega

theorem both_exponents_le_cap_of_cutoff_forcing
    {S : Finset ℕ} {a e L K : ℕ} (hcard : S.card ≤ 2*L+K)
    (hforceA : ∀ H : ℕ, 2 ≤ H → 2*(chainCap H)^2+5 ≤ a →
      ∃ q ∈ S, H < q ∧ q ≤ nextCutoff L H)
    (hforceE : ∀ H : ℕ, 2 ≤ H → 2*(chainCap H)^2+5 ≤ e →
      ∃ q ∈ S, H < q ∧ q ≤ nextCutoff L H) :
    max a e ≤ exponentCap L K := by
  exact max_le (exponent_le_cap_of_cutoff_forcing hcard hforceA)
    (exponent_le_cap_of_cutoff_forcing hcard hforceE)

#print axioms chainCap_monotone
#print axioms nextCutoff_gt_chainCap
#print axioms cutoff_strictMono
#print axioms card_ge_of_interval_witnesses
#print axioms exponent_le_cap_of_cutoff_forcing
#print axioms both_exponents_le_cap_of_cutoff_forcing

end Erdos1052Phase7.FiniteThreshold
