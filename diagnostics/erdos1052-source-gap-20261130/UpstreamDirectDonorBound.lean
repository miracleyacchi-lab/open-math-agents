/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Extracted without changing theorem bodies from @ryouiki, PR #86393:
https://github.com/lefttosolve2/open-math-agents/pull/86393
head 0e6ee12f460d6c9af94cfe77fb0dd9f6e5db8fe9,
reductions/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean.

Upstream CI job 141331525576 accepted the reduction on
2026-11-29T11:56:55Z with only propext, Classical.choice, Quot.sound.

This file extracts the unconditional numeric theorem only. Its application
requires the explicit sixfold size hypothesis; no global exponent bound is claimed.
-/

namespace OMA.DirectDonorThree

private theorem complement {Q p t : ℕ} (hdiv : Q ∣ p+1) (hone : p*t ≡ 1 [MOD Q]) :
    Q ∣ t+1 := by
  have hzero := hdiv.modEq_zero_nat.mul_right t
  rw [Nat.add_mul, one_mul, zero_mul] at hzero
  rw [Nat.add_comm t]
  exact Nat.modEq_zero_iff_dvd.mp ((hone.add_right t).symm.trans hzero)

/-- The repeated component supplying a mixed donor has exponent strictly
greater than three times the valuation returned by that donor. -/
theorem bound {p q k e : ℕ} (hp : p.Prime) (hq : 3 ≤ q) (hk : 0 < k) (hke : k ≤ e)
    (hdiv : q^k ∣ p+1) (hsize : 6*q^k ≤ p+1) (hback : p ∣ q^e+1) : 3*k < e := by
  let Q := q^k
  have hQ : 3 ≤ Q := hq.trans (by simpa [Q] using Nat.pow_le_pow_right (by omega : 0<q) (show 1 ≤ k by omega))
  change Q ∣ p+1 at hdiv
  change 6*Q ≤ p+1 at hsize
  obtain ⟨t, ht⟩ := hback
  have hqe : Q ∣ q^e := pow_dvd_pow q hke
  have htdiv : Q ∣ t+1 := by
    apply complement hdiv
    rw [←ht]
    simpa only [zero_add] using hqe.modEq_zero_nat.add_right 1
  have htle := Nat.le_of_dvd (by omega : 0<t+1) htdiv
  have htwo : 2*k < e := by
    by_contra! bad
    have high : q^e ≤ Q^2 := by
      have cmp := Nat.pow_le_pow_right (by omega : 0<q) bad
      simpa only [Q, Nat.mul_comm 2 k, pow_mul] using cmp
    have low := Nat.mul_le_mul (show 3*Q ≤ p by omega) (show Q ≤ 2*t by omega)
    nlinarith only [low, high, ht, show 9 ≤ Q*Q from Nat.mul_le_mul hQ hQ]
  obtain ⟨x, hx⟩ := hdiv
  obtain ⟨y, hy⟩ := htdiv
  have hx6 : 6 ≤ x := by
    exact Nat.le_of_mul_le_mul_left (show Q*6 ≤ Q*x by omega) (by omega)
  have hy1 : 1 ≤ y := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero (by omega : y≤0), Nat.mul_zero] at hy
    omega
  have hid : q^e + Q*(x+y) = Q^2*(x*y) := by
    have eq : q^e + (p+1)+(t+1) = (p+1)*(t+1) := by nlinarith only [ht]
    rw [hx,hy] at eq
    nlinarith only [eq]
  have div2 : Q*Q ∣ q^e := by
    simpa only [Q, ←pow_add, ←two_mul] using (pow_dvd_pow q htwo.le)
  have dsum : Q ∣ x+y := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<Q)
    apply (Nat.dvd_add_iff_right div2).mpr
    rw [hid, pow_two]
    exact dvd_mul_right _ _
  have sumlarge := Nat.le_of_dvd (by omega : 0 < x+y) dsum
  have hxy : x+y ≤ x*y+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y≠0)
    simp only [Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le (u*v)]
  have hcube : Q^3 < 3*q^e := by
    by_cases small : Q=3
    · rw [small] at hid ⊢
      nlinarith only [hx6,hy1,hid,hxy]
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le' sumlarge
      have hstep := Nat.mul_le_mul_left (Q^2) hxy
      have hQQ : Q ≤ Q^2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left Q (show 1≤Q by omega)
      have htail := Nat.mul_le_mul_right v hQQ
      have hfour := Nat.mul_le_mul_right (Q^2) (show 4≤Q by omega)
      have hpos : 0<Q^2 := by positivity
      rw [hv] at hid hstep
      nlinarith only [hid,hstep,htail,hfour,hpos]
  have hthree : 3*k ≤ e := by
    by_contra! bad
    have hle := Nat.pow_le_pow_right (by omega : 0<q) (show e+1 ≤ 3*k by omega)
    have scaled := Nat.mul_le_mul_right (q^e) hq
    rw [pow_succ, Nat.mul_comm 3 k, pow_mul] at hle
    change q^e*q ≤ Q^3 at hle
    nlinarith only [scaled, hle, hcube]
  by_contra! bad
  have ee : e = k*3 := by omega
  let F := Q^2-Q+1
  have hF : F+Q = Q^2+1 := by
    dsimp [F]
    have : Q ≤ Q^2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left Q (show 1≤Q by omega)
    omega
  have fact : Q^3+1 = (Q+1)*F := by
    have mul := congrArg (fun v : ℕ => Q*v) hF
    change Q*(F+Q) = Q*(Q^2+1) at mul
    nlinarith only [mul,hF]
  have hpf : p ∣ F := by
    have hd : p ∣ q^e+1 := ⟨t,ht⟩
    rw [ee, pow_mul] at hd
    change p ∣ Q^3+1 at hd
    rw [fact] at hd
    exact (hp.dvd_mul.mp hd).resolve_left (fun d => by
      have := Nat.le_of_dvd (by omega : 0<Q+1) d
      omega)
  obtain ⟨s,hs⟩ := hpf
  have modF : F ≡ 1 [MOD Q] := by
    apply Nat.ModEq.add_right_cancel' Q
    rw [hF]
    have dQ : Q ∣ Q^2 := by rw [pow_two]; exact dvd_mul_right _ _
    simpa only [zero_add, Nat.add_comm 1 Q, Nat.modEq_iff_dvd] using
      (dQ.modEq_zero_nat.add_right 1).trans ((dvd_refl Q).zero_modEq_nat.add_right 1)
  have hsdiv : Q ∣ s+1 := complement (by exact ⟨x,hx⟩) (hs ▸ modF)
  have hsl := Nat.le_of_dvd (by omega : 0<s+1) hsdiv
  have b := Nat.mul_le_mul (show 3*Q ≤ p by omega) (show Q ≤ 2*s by omega)
  nlinarith only [b, hs, hF, hQ, show 9 ≤ Q*Q from Nat.mul_le_mul hQ hQ]

end OMA.DirectDonorThree

#print axioms OMA.DirectDonorThree.bound

