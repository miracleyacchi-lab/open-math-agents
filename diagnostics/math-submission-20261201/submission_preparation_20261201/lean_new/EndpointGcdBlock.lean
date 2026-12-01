import PrimeRayFiniteBlock
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
A valuation-free bridge from endpoint remainders to the finite block theorem.

For `Q = D * R!`, blocks on which `gcd (A i) Q` is constant have
smooth/free normalized remainders. This permits a deliberately coarse,
entirely elementary global stopping bound.
-/

namespace EndpointGcdBlock

/-- Equality of gcds against Q implies equality against any divisor of Q. -/
theorem gcd_eq_of_gcd_eq_multiple {A B D Q : ℕ} (hDQ : D ∣ Q)
    (heq : Nat.gcd A Q = Nat.gcd B Q) : Nat.gcd A D = Nat.gcd B D := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h : Nat.gcd A D ∣ Nat.gcd A Q :=
        Nat.dvd_gcd (Nat.gcd_dvd_left A D)
          (dvd_trans (Nat.gcd_dvd_right A D) hDQ)
      rw [heq] at h
      exact dvd_trans h (Nat.gcd_dvd_left B Q)
    · exact Nat.gcd_dvd_right A D
  · apply Nat.dvd_gcd
    · have h : Nat.gcd B D ∣ Nat.gcd B Q :=
        Nat.dvd_gcd (Nat.gcd_dvd_left B D)
          (dvd_trans (Nat.gcd_dvd_right B D) hDQ)
      rw [← heq] at h
      exact dvd_trans h (Nat.gcd_dvd_left A Q)
    · exact Nat.gcd_dvd_right B D

/-- A factor G*q already divides A if multiplication by a multiple of q
does not change its gcd against a number divisible by G*q. -/
theorem saturated_factor_dvd {A m G q Q : ℕ}
    (hGA : G ∣ A) (hqm : q ∣ m) (hGqQ : G * q ∣ Q)
    (hstable : Nat.gcd (m * A) Q = Nat.gcd A Q) : G * q ∣ A := by
  have hprod : G * q ∣ m * A := by
    simpa [Nat.mul_comm] using Nat.mul_dvd_mul hGA hqm
  have hdiv : G * q ∣ Nat.gcd (m * A) Q := Nat.dvd_gcd hprod hGqQ
  rw [hstable] at hdiv
  exact dvd_trans hdiv (Nat.gcd_dvd_left A Q)

/-- A constant gcd block of endpoint remainders has fewer than H*p₀ edges.
No prime-valuation function is used, and multiplier support is derived. -/
theorem stable_gcd_block_length (p A m r : ℕ → ℕ) {N C D H R : ℕ}
    (hD : 0 < D)
    (hprime : ∀ i ≤ N, (p i).Prime)
    (hlarge : ∀ i ≤ N, R < p i)
    (hm : ∀ i < N, 2 ≤ m i ∧ m i ≤ R)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i < N, A (i + 1) = m i * A i)
    (hr : ∀ i ≤ N, 1 ≤ r i ∧ r i ≤ H)
    (hrstep : ∀ i < N, r (i + 1) + D = m i * r i)
    (hidentity : ∀ i ≤ N, D * p i = C * A i + r i)
    (hstable : ∀ i ≤ N,
      Nat.gcd (A i) (D * R.factorial) = Nat.gcd (A 0) (D * R.factorial)) :
    N < H * p 0 := by
  let Q := D * R.factorial
  let G := Nat.gcd D (A 0)
  let d := D / G
  let z : ℕ → ℕ := fun i => r i / G
  have hDQ : D ∣ Q := dvd_mul_right D R.factorial
  have hG : ∀ i ≤ N, Nat.gcd D (A i) = G := by
    intro i hi
    have he := gcd_eq_of_gcd_eq_multiple hDQ (hstable i hi)
    simpa only [Nat.gcd_comm] using he
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_left (A 0) hD
  have hGD : G ∣ D := Nat.gcd_dvd_left D (A 0)
  have hGA : ∀ i ≤ N, G ∣ A i := by
    intro i hi
    rw [← hG i hi]
    exact Nat.gcd_dvd_right D (A i)
  have hGr : ∀ i ≤ N, G ∣ r i := by
    intro i hi
    have hleft : G ∣ D * p i := dvd_mul_of_dvd_left hGD (p i)
    rw [hidentity i hi] at hleft
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (hGA i hi) C)).mpr hleft
  have hdmul : G * d = D := Nat.mul_div_cancel' hGD
  have hzmul : ∀ i ≤ N, G * z i = r i := by
    intro i hi
    exact Nat.mul_div_cancel' (hGr i hi)
  have hz : ∀ i ≤ N, 1 ≤ z i ∧ z i ≤ H := by
    intro i hi
    have hri := hr i hi
    have he := hzmul i hi
    constructor
    · by_contra hn
      have hz0 : z i = 0 := by omega
      rw [hz0, Nat.mul_zero] at he
      omega
    · have hle := Nat.le_mul_of_pos_left (z i) hGpos
      omega
  have hzstep : ∀ i < N, z (i + 1) + d = m i * z i := by
    intro i hi
    apply Nat.eq_of_mul_eq_mul_left hGpos
    calc
      G * (z (i + 1) + d) = r (i + 1) + D := by
        rw [Nat.mul_add, hzmul (i + 1) (by omega), hdmul]
      _ = m i * r i := hrstep i hi
      _ = G * (m i * z i) := by rw [← hzmul i (by omega)]; ring
  have hnorm : ∀ i ≤ N, d * p i = C * (A i / G) + z i := by
    intro i hi
    apply Nat.eq_of_mul_eq_mul_left hGpos
    calc
      G * (d * p i) = D * p i := by rw [← Nat.mul_assoc, hdmul]
      _ = C * A i + r i := hidentity i hi
      _ = G * (C * (A i / G) + z i) := by
        conv_lhs => rw [← Nat.mul_div_cancel' (hGA i hi), ← hzmul i hi]
        ring
  have hqA : ∀ i j, i ≤ N → j < N → ∀ q, q.Prime → q ∣ m j →
      q ∣ A i / G := by
    intro i j hi hj q hq hqm
    have hqR : q ≤ R := le_trans (Nat.le_of_dvd (by have := (hm j hj).1; omega) hqm)
      (hm j hj).2
    have hGqQ : G * q ∣ Q := Nat.mul_dvd_mul hGD (Nat.dvd_factorial hq.pos hqR)
    have heq : Nat.gcd (m j * A j) Q = Nat.gcd (A j) Q := by
      rw [← hAstep j hj]
      exact (hstable (j + 1) (by omega)).trans (hstable j (by omega)).symm
    have hGqA : G * q ∣ A j :=
      saturated_factor_dvd (hGA j (by omega)) hqm hGqQ heq
    have hGqgcd : G * q ∣ Nat.gcd (A j) Q := Nat.dvd_gcd hGqA hGqQ
    have heij : Nat.gcd (A j) Q = Nat.gcd (A i) Q :=
      (hstable j (by omega)).trans (hstable i hi).symm
    rw [heij] at hGqgcd
    exact Nat.dvd_div_of_mul_dvd (dvd_trans hGqgcd (Nat.gcd_dvd_left (A i) Q))
  apply PrimeRayFiniteBlock.prime_block_length_of_coprime p z m
    hprime (fun i hi => (hm i hi).1) hpstep hz hzstep
  · intro i j hi hj
    apply Nat.coprime_of_dvd
    intro q hq hqz hqm
    have hqAi := hqA i j (by omega) hj q hq hqm
    have hco : Nat.Coprime d (A i / G) := by
      have hc := Nat.coprime_div_gcd_div_gcd
        (Nat.gcd_pos_of_pos_left (A i) hD)
      simpa only [hG i (by omega)] using hc
    have hqd : ¬ q ∣ d := by
      intro hdiv
      exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hdiv hqAi hco
    have hqR : q ≤ R := le_trans (Nat.le_of_dvd (by have := (hm j hj).1; omega) hqm)
      (hm j hj).2
    have hqpi : ¬ q ∣ p i := by
      intro hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime i (by omega))).mp hdiv
      have hbig := hlarge i (by omega)
      omega
    have hqprod : q ∣ d * p i := by
      rw [hnorm i (by omega)]
      exact Nat.dvd_add (dvd_mul_of_dvd_right hqAi C) hqz
    exact (hq.dvd_mul.mp hqprod).elim hqd hqpi
  · intro i hi
    apply (hprime 0 (by omega)).coprime_iff_not_dvd.mpr
    intro hdiv
    have hle := Nat.le_of_dvd (by have := (hm i hi).1; omega) hdiv
    have hbound := (hm i hi).2
    have hbig := hlarge 0 (by omega)
    omega

end EndpointGcdBlock

#print axioms EndpointGcdBlock.stable_gcd_block_length
