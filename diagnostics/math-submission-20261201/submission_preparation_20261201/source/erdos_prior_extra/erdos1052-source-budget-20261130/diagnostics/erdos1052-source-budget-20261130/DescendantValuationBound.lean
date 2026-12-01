/-
SPDX-License-Identifier: Apache-2.0
Research development, 2026-11-30.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valuation bounds along finite odd successor paths

These are arithmetic statements about descendants of a divisor of `5^e+1`
or `2^a+1`. They do not assert the global Erdős 1052 boundedness hypothesis.
-/

namespace Erdos1052Descendant

/-- Arithmetic core of the five-source descendant estimate. -/
theorem five_arithmetic_core {u w K s t : ℕ}
    (hw : 1 ≤ w) (hs : 1 ≤ s) (ht : 2 ≤ t)
    (hbalance : 5 ^ u + s = K * t)
    (hbudget : 5 ^ w * s ≤ 2 * K) (hfour : 4 ∣ K * t) :
    w < u := by
  have hk : 5 ≤ 5 ^ w := by
    calc 5 = 5 ^ 1 := by norm_num
         _ ≤ 5 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hN : 1 ≤ 5 ^ u := Nat.one_le_pow _ _ (by decide)
  have hKt : 2 * K ≤ K * t := by
    simpa only [Nat.mul_comm 2 K] using Nat.mul_le_mul_left K ht
  have hks : 5 ^ w * s ≤ 5 ^ u + s := by omega
  have hsub : 5 ^ w - 1 + 1 = 5 ^ w := by omega
  have hlinear : 5 ^ w ≤ 5 ^ u + 1 := by
    have hmul := Nat.mul_le_mul_left (5 ^ w - 1) hs
    nlinarith
  have hwu : w ≤ u := by
    by_contra h
    have hup : u + 1 ≤ w := by omega
    have hpow : 5 ^ u * 5 ≤ 5 ^ w := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hup
    omega
  by_contra h
  have hueq : u = w := by omega
  subst u
  have hmod : 5 ^ w % 4 = 1 := by norm_num [Nat.pow_mod]
  have hzero : (5 ^ w + s) % 4 = 0 := by
    rw [hbalance]
    exact Nat.mod_eq_zero_of_dvd hfour
  have hs3 : 3 ≤ s := by omega
  have hmul := Nat.mul_le_mul_left (5 ^ w - 1) hs3
  nlinarith

/-- A finite path from an odd descendant to an odd ancestor. An edge points
upwards: the ancestor plus one is an even multiple of the child. Primality
is deliberately unnecessary for this arithmetic abstraction. -/
inductive OddSuccPath (p : ℕ) : ℕ → Prop
  | refl (hp : Odd p) (hp3 : 3 ≤ p) : OddSuccPath p p
  | extend {r r' m : ℕ} (path : OddSuccPath p r)
      (hm : Even m) (hm2 : 2 ≤ m) (edge : r' + 1 = m * r) :
      OddSuccPath p r'

/-- Affine data of a path. Nontrivial paths have even leading coefficient. -/
theorem path_data {p r : ℕ} (path : OddSuccPath p r) :
    Odd p ∧ 3 ≤ p ∧ Odd r ∧ p ≤ r ∧
      ∃ A D : ℕ, 1 ≤ A ∧ A ≤ D ∧ D < 2 * A ∧
        r + D = A * (p + 1) ∧ ((A = 1 ∧ D = 1) ∨ Even A) := by
  induction path with
  | refl hp hp3 =>
    refine ⟨hp, hp3, hp, le_rfl, 1, 1, by omega, by omega, by omega, ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp
  | @extend r r' m path hm hm2 edge ih =>
    obtain ⟨hp, hp3, hr, hpr, A, D, hA, hAD, hD, hEq, _⟩ := ih
    have heven : Even (r' + 1) := by rw [edge]; exact hm.mul_right r
    have hr' : Odd r' := by
      have h := Nat.even_iff.mp heven
      exact Nat.odd_iff.mpr (by omega)
    have hrr : r ≤ r' := by
      have hmul := Nat.mul_le_mul_right r hm2
      nlinarith
    refine ⟨hp, hp3, hr', hpr.trans hrr, m * A, m * D + 1,
      by nlinarith, ?_, ?_, ?_, Or.inr (hm.mul_right A)⟩
    · have hmul := Nat.mul_le_mul_left m hAD
      omega
    · have hmul := Nat.mul_le_mul_left m (show D + 1 ≤ 2 * A by omega)
      nlinarith
    · calc
        r' + (m * D + 1) = (r' + 1) + m * D := by omega
        _ = m * (r + D) := by rw [edge]; ring
        _ = m * (A * (p + 1)) := by rw [hEq]
        _ = (m * A) * (p + 1) := by ring

/-- A five-power dividing a descendant's successor cannot exceed the source
exponent. This follows from sizes alone, without a unitary-perfect balance. -/
theorem five_power_le_source {p r e w : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 5 ^ e + 1) (hpow : 5 ^ w ∣ p + 1) : w ≤ e := by
  obtain ⟨_, hp3, _, hpr, _⟩ := path_data path
  have hrle : r ≤ 5 ^ e + 1 := Nat.le_of_dvd (by positivity) hroot
  have hwle : 5 ^ w ≤ p + 1 := Nat.le_of_dvd (by omega) hpow
  have hepos : 1 ≤ 5 ^ e := Nat.one_le_pow _ _ (by decide)
  by_contra h
  have hpower : 5 ^ e * 5 ≤ 5 ^ w := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Every positive five-power in the successor of a five-source descendant
uses strictly less than half of the source exponent. -/
theorem five_descendant_power_bound {p r e w : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 5 ^ e + 1) (hw : 1 ≤ w) (hpow : 5 ^ w ∣ p + 1) :
    2 * w < e := by
  have hwe := five_power_le_source path hroot hpow
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hwe
  obtain ⟨hp, hp3, hr, hpr, A, D, hA, hAD, hD, hpath, _⟩ := path_data path
  obtain ⟨c, hc⟩ := hroot
  obtain ⟨t, ht⟩ := hpow
  have hceven : Even c := by
    have hfive : Odd (5 ^ (w + u)) := (by decide : Odd (5 : ℕ)).pow
    have h := hfive.add_one
    rw [hc] at h
    exact (Nat.even_mul.mp h).resolve_left (Nat.not_even_iff_odd.mpr hr)
  have hteven : Even t := by
    have h := hp.add_one
    rw [ht] at h
    exact (Nat.even_mul.mp h).resolve_left
      (Nat.not_even_iff_odd.mpr (show Odd (5 ^ w) from (by decide : Odd (5 : ℕ)).pow))
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hc2 : 2 ≤ c := by have h := Nat.even_iff.mp hceven; omega
  have ht2 : 2 ≤ t := by have h := Nat.even_iff.mp hteven; omega
  have hsum : 5 ^ w * 5 ^ u + (c * D + 1) = 5 ^ w * (c * A * t) := by
    calc
      5 ^ w * 5 ^ u + (c * D + 1) = (5 ^ (w + u) + 1) + c * D := by
        rw [pow_add]; ring
      _ = c * (r + D) := by rw [hc]; ring
      _ = c * (A * (p + 1)) := by rw [hpath]
      _ = 5 ^ w * (c * A * t) := by rw [ht]; ring
  have hsdiv : 5 ^ w ∣ c * D + 1 := by
    apply (Nat.dvd_add_right (dvd_mul_right (5 ^ w) (5 ^ u))).mp
    rw [hsum]
    exact dvd_mul_right _ _
  obtain ⟨s, hs⟩ := hsdiv
  have hs1 : 1 ≤ s := by
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs
    omega
  have hbalance : 5 ^ u + s = (c * A) * t := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 5))
    calc
      5 ^ w * (5 ^ u + s) = 5 ^ w * 5 ^ u + (c * D + 1) := by rw [hs]; ring
      _ = 5 ^ w * ((c * A) * t) := hsum
  have hbudget : 5 ^ w * s ≤ 2 * (c * A) := by
    have hmul := Nat.mul_le_mul_left c (show D + 1 ≤ 2 * A by omega)
    nlinarith
  have hfour : 4 ∣ (c * A) * t := by
    obtain ⟨i, hi⟩ := even_iff_exists_two_mul.mp (hceven.mul_right A)
    obtain ⟨j, hj⟩ := even_iff_exists_two_mul.mp hteven
    refine ⟨i * j, ?_⟩
    rw [hi, hj]
    ring
  have hwu := five_arithmetic_core hw hs1 ht2 hbalance hbudget hfour
  omega

/-- The valuation formulation, using natural factorization. No assumption
that any vertex differs from five is needed. -/
theorem five_descendant_valuation_bound {p r e : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 5 ^ e + 1) (hw : 1 ≤ (p + 1).factorization 5) :
    2 * (p + 1).factorization 5 < e := by
  apply five_descendant_power_bound path hroot hw
  exact ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by omega)).mpr le_rfl

/-- Arithmetic core of the stronger binary-source bound. The parity
alternative records that a nontrivial path has an even leading coefficient. -/
theorem two_arithmetic_core {u w c A D s t : ℕ}
    (hw : 3 ≤ w) (hc : 1 ≤ c) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hD : D < 2 * A) (hbalance : 2 ^ u + s = (c * A) * t)
    (hdiv : 2 ^ w * s = c * D + 1)
    (hshape : (A = 1 ∧ D = 1) ∨ Even A) : w ≤ u := by
  have hk : 8 ≤ 2 ^ w := by
    calc 8 = 2 ^ 3 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hbudget : 2 ^ w * s ≤ 2 * (c * A) := by
    have hmul := Nat.mul_le_mul_left c (show D + 1 ≤ 2 * A by omega)
    nlinarith
  have hKt : c * A ≤ (c * A) * t := by
    simpa using Nat.mul_le_mul_left (c * A) ht
  have hks : 2 ^ w * s ≤ 2 * (2 ^ u + s) := by omega
  have hsub : 2 ^ w - 2 + 2 = 2 ^ w := by omega
  have hlinear : 2 ^ w ≤ 2 * 2 ^ u + 2 := by
    have hmul := Nat.mul_le_mul_left (2 ^ w - 2) hs
    nlinarith
  have hweak : w ≤ u + 1 := by
    by_contra h
    have hpow : 2 ^ u * 4 ≤ 2 ^ w := by
      calc 2 ^ u * 4 = 2 ^ (u + 2) := by rw [pow_add]; norm_num
           _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_contra h
  have hwu : w = u + 1 := by omega
  have hpower : 2 ^ w = 2 * 2 ^ u := by rw [hwu, pow_succ]; omega
  have hN4 : 4 ≤ 2 ^ u := by omega
  have hs_eq : s = 1 := by
    by_contra hne
    have hs2 : 2 ≤ s := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ w - 2) hs2
    nlinarith
  have hu0 : u ≠ 0 := by omega
  have hNeven : Even (2 ^ u) := (by decide : Even (2 : ℕ)).pow_of_ne_zero hu0
  have hodd : Odd ((c * A) * t) := by
    rw [← hbalance, hs_eq]
    exact hNeven.add_one
  rcases hshape with ⟨hA, hD1⟩ | hAeven
  · subst A D
    simp only [mul_one, hs_eq] at hdiv hbalance hKt
    omega
  · exact (Nat.not_even_iff_odd.mpr hodd) ((hAeven.mul_left c).mul_right t)

/-- A binary power in a successor cannot exceed a source exponent at least
two. This estimate also uses only the monotonicity of the path. -/
theorem two_power_le_source {p r a w : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 2 ^ a + 1) (ha : 2 ≤ a) (hpow : 2 ^ w ∣ p + 1) : w ≤ a := by
  obtain ⟨_, hp3, _, hpr, _⟩ := path_data path
  have hrle : r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hroot
  have hwle : 2 ^ w ≤ p + 1 := Nat.le_of_dvd (by omega) hpow
  have ha4 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
         _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  by_contra h
  have hpower : 2 ^ a * 2 ≤ 2 ^ w := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Every binary power in the successor of a binary-source descendant uses
at most half the source exponent, provided that exponent is at least four. -/
theorem two_descendant_power_bound {p r a w : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 2 ^ a + 1) (ha : 4 ≤ a) (hpow : 2 ^ w ∣ p + 1) :
    2 * w ≤ a := by
  by_cases hwsmall : w ≤ 2
  · omega
  have hw : 3 ≤ w := by omega
  have hwa := two_power_le_source path hroot (by omega) hpow
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hwa
  obtain ⟨hp, hp3, hr, hpr, A, D, hA, hAD, hD, hpath, hshape⟩ := path_data path
  obtain ⟨c, hc⟩ := hroot
  obtain ⟨t, ht⟩ := hpow
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hsum : 2 ^ w * 2 ^ u + (c * D + 1) = 2 ^ w * (c * A * t) := by
    calc
      2 ^ w * 2 ^ u + (c * D + 1) = (2 ^ (w + u) + 1) + c * D := by
        rw [pow_add]; ring
      _ = c * (r + D) := by rw [hc]; ring
      _ = c * (A * (p + 1)) := by rw [hpath]
      _ = 2 ^ w * (c * A * t) := by rw [ht]; ring
  have hsdiv : 2 ^ w ∣ c * D + 1 := by
    apply (Nat.dvd_add_right (dvd_mul_right (2 ^ w) (2 ^ u))).mp
    rw [hsum]
    exact dvd_mul_right _ _
  obtain ⟨s, hs⟩ := hsdiv
  have hs1 : 1 ≤ s := by
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs
    omega
  have hbalance : 2 ^ u + s = (c * A) * t := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2))
    calc
      2 ^ w * (2 ^ u + s) = 2 ^ w * 2 ^ u + (c * D + 1) := by rw [hs]; ring
      _ = 2 ^ w * ((c * A) * t) := hsum
  have hwu := two_arithmetic_core hw (by omega : 1 ≤ c) hs1 (by omega : 1 ≤ t)
    hD hbalance hs.symm hshape
  omega

/-- Binary valuation form of the descendant bound. -/
theorem two_descendant_valuation_bound {p r a : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 2 ^ a + 1) (ha : 4 ≤ a) :
    2 * (p + 1).factorization 2 ≤ a := by
  apply two_descendant_power_bound path hroot ha
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl

/-- Prime-successor edges are instances of the abstract path relation. -/
theorem OddSuccPath.extend_of_odd {p r r' : ℕ} (path : OddSuccPath p r)
    (hodd : Odd r') (hdiv : r ∣ r' + 1) : OddSuccPath p r' := by
  obtain ⟨m, hm⟩ := hdiv
  have hr : Odd r := (path_data path).2.2.1
  have hmeven : Even m := by
    have h := hodd.add_one
    rw [hm] at h
    exact (Nat.even_mul.mp h).resolve_left (Nat.not_even_iff_odd.mpr hr)
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  apply OddSuccPath.extend path hmeven
  · have h := Nat.even_iff.mp hmeven
    omega
  · simpa only [Nat.mul_comm] using hm

theorem OddSuccPath.refl_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    OddSuccPath p p :=
  .refl (hp.odd_of_ne_two hp2) (by have := hp.two_le; omega)

theorem OddSuccPath.extend_of_prime {p r r' : ℕ} (path : OddSuccPath p r)
    (hr' : r'.Prime) (hr'2 : r' ≠ 2) (hdiv : r ∣ r' + 1) : OddSuccPath p r' :=
  path.extend_of_odd (hr'.odd_of_ne_two hr'2) hdiv

/-- The five-source statement written directly with `padicValNat`. -/
theorem five_descendant_padicValNat_bound {p r e : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 5 ^ e + 1) (hw : 1 ≤ padicValNat 5 (p + 1)) :
    2 * padicValNat 5 (p + 1) < e := by
  have heq := Nat.factorization_def (p + 1) (by decide : Nat.Prime 5)
  rw [← heq] at hw ⊢
  exact five_descendant_valuation_bound path hroot hw

/-- The binary-source statement written directly with `padicValNat`. -/
theorem two_descendant_padicValNat_bound {p r a : ℕ} (path : OddSuccPath p r)
    (hroot : r ∣ 2 ^ a + 1) (ha : 4 ≤ a) :
    2 * padicValNat 2 (p + 1) ≤ a := by
  rw [← Nat.factorization_def (p + 1) Nat.prime_two]
  exact two_descendant_valuation_bound path hroot ha

#print axioms five_arithmetic_core
#print axioms five_descendant_power_bound
#print axioms five_descendant_valuation_bound
#print axioms two_arithmetic_core
#print axioms two_descendant_power_bound
#print axioms two_descendant_valuation_bound
#print axioms five_descendant_padicValNat_bound
#print axioms two_descendant_padicValNat_bound

end Erdos1052Descendant
