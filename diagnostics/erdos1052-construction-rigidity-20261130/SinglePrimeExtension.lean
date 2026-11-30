/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact one-prime extension at a fixed odd component

This classifies the numerical identity required when a single new ordinary
prime is added while only the binary exponent changes. The obstruction is
uniform in both exponents and is not a finite congruence search.
-/

namespace Erdos1052SingleExtension

open scoped BigOperators

theorem pow_remainder_mod_mersenne (a d : ℕ) (_hd : 1 ≤ d) :
    2^a ≡ 2^(a%d) [MOD 2^d-1] := by
  have hbase : 2^d ≡ 1 [MOD 2^d-1] := by
    have hp : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    change 2^d % (2^d-1) = 1 % (2^d-1)
    have heq : 2^d = (2^d-1)+1 := by omega
    rw [heq]
    simp
  have h := (hbase.pow (a/d)).mul (Nat.ModEq.refl (2^(a%d)))
  simpa only [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] using h

/-- The Mersenne denominator can divide a binary successor only in two
uniform cases. -/
theorem mersenne_divides_successor {a d : ℕ} (hd : 0 < d)
    (hdiv : 2^d-1 ∣ 2^a+1) :
    d = 1 ∨ (d = 2 ∧ Odd a) := by
  have hm := (pow_remainder_mod_mersenne a d (by omega)).add_right 1
  have smallDiv : 2^d-1 ∣ 2^(a%d)+1 := by
    exact (hm.dvd_iff dvd_rfl).mp hdiv
  have rlt : a%d < d := Nat.mod_lt _ hd
  have bound : 2^d-1 ≤ 2^(a%d)+1 :=
    Nat.le_of_dvd (by positivity) smallDiv
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  have hd2 : d = 2 := by
    by_contra hn
    have d3 : 3 ≤ d := by omega
    have exp : 2^(a%d) ≤ 2^(d-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have four : 4 ≤ 2^(d-1) := by
      calc
        4 = 2^2 := by norm_num
        _ ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have succ : 2^d = 2^(d-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    omega
  refine Or.inr ⟨hd2, ?_⟩
  subst d
  have rem : a%2 = 1 := by
    by_contra hn
    have hz : a%2 = 0 := by omega
    norm_num [hz] at smallDiv
  exact Nat.odd_iff.mpr rem

/-- The exact rational-product identity forces the denominator equation. -/
theorem singleton_denominator {a d r : ℕ} (_hd : 0 < d)
    (balance : (2^(a+d)+1)*(r+1) = 2^d*(2^a+1)*r) :
    (2^d-1)*r = 2^(a+d)+1 := by
  have hp : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have hsub := Nat.sub_add_cancel hp
  rw [pow_add] at balance ⊢
  nlinarith

/-- Complete numerical classification for one new component at fixed odd part. -/
theorem singleton_extension_classification {a d r : ℕ} (hd : 0 < d)
    (balance : (2^(a+d)+1)*(r+1) = 2^d*(2^a+1)*r) :
    (d = 1 ∧ r = 2^(a+1)+1) ∨
      (d = 2 ∧ Odd a ∧ 3*r = 2^(a+2)+1) := by
  have denominator := singleton_denominator hd balance
  have hp : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have hsub := Nat.sub_add_cancel hp
  have split : 2^(a+d)+1 = 2^a*(2^d-1)+(2^a+1) := by
    rw [pow_add]
    calc
      2^a*2^d+1 = 2^a*((2^d-1)+1)+1 := by rw [hsub]
      _ = _ := by ring
  have hdiv : 2^d-1 ∣ 2^a+1 := by
    have hall : 2^d-1 ∣ 2^(a+d)+1 := ⟨r, denominator.symm⟩
    rw [split] at hall
    exact (Nat.dvd_add_right (dvd_mul_left (2^d-1) (2^a))).mp hall
  rcases mersenne_divides_successor hd hdiv with h1 | ⟨h2, ha⟩
  · subst d
    exact Or.inl ⟨rfl, by simpa using denominator⟩
  · subst d
    exact Or.inr ⟨rfl, ha, by simpa using denominator⟩

/-- The d=1 identity is an actual abundance-preserving construction whenever
the new component is prime and does not reuse an existing prime base. -/
theorem binary_step_identity (a : ℕ) :
    (2^(a+1)+1)*((2^(a+1)+1)+1) =
      2*(2^a+1)*(2^(a+1)+1) := by
  rw [pow_succ]
  ring

/-- The explicit H2 residue exclusions already eliminate the d=2 case
above a=1. This does not assume a global exponent bound. -/
theorem singleton_extension_under_residue_filters {a d r : ℕ}
    (ha : 1 < a) (hd : 0 < d) (hr : r.Prime)
    (h3 : a%6 ≠ 3) (h5 : a%6 ≠ 5)
    (balance : (2^(a+d)+1)*(r+1) = 2^d*(2^a+1)*r) :
    d = 1 ∧ r = 2^(a+1)+1 := by
  rcases singleton_extension_classification hd balance with h | ⟨hd2, haodd, heq⟩
  · exact h
  have ha1 : a%6 = 1 := by
    have ho := Nat.odd_iff.mp haodd
    omega
  have hexp : a+2 = 6*(a/6)+3 := by
    have h := Nat.mod_add_div a 6
    omega
  have hmod : 2^(a+2) ≡ 8 [MOD 9] := by
    rw [hexp, pow_add, pow_mul]
    have h := (show (2 : ℕ)^6 ≡ 1 [MOD 9] by decide).pow (a/6)
    convert h.mul_right (8 : ℕ) using 1 <;> norm_num
  have h9 : 9 ∣ 3*r := by
    rw [heq]
    have hm := hmod.add_right 1
    exact (hm.dvd_iff dvd_rfl).mpr (by decide)
  have hthree : 3 ∣ r :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h9
  have hr3 : r = 3 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hthree).symm
  have large : 16 ≤ 2^(a+2) := by
    calc
      16 = 2^4 := by norm_num
      _ ≤ 2^(a+2) := Nat.pow_le_pow_right (by decide) (by omega)
  subst r
  omega

/-- Specialized from Mathlib's Nat.pow_of_pow_add_prime, by Moritz
Firsching and Ralf Stephan (Apache-2.0). The thin proof avoids importing
the quadratic reciprocity and Lucas primality developments. -/
theorem prime_binary_successor_exponent {n : ℕ} (hn : n ≠ 0)
    (hp : (2^n+1).Prime) : ∃ s : ℕ, n = 2^s := by
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [pow_mul] at hp
  use s
  have ha : 1 < (2 : ℕ)^(2^s) :=
    one_lt_pow₀ (by decide) (pow_ne_zero s two_ne_zero)
  have h := hm.nat_add_dvd_pow_add_pow ((2 : ℕ)^(2^s)) 1
  rw [one_pow, hp.dvd_iff_eq (Nat.lt_add_right 1 ha).ne',
    add_left_inj, Nat.pow_eq_self_iff ha] at h
  rw [h, mul_one]

theorem prime_next_binary_source_forces_odd {a : ℕ} (ha : 0 < a)
    (hp : (2^(a+1)+1).Prime) : Odd a := by
  obtain ⟨s, hs⟩ := prime_binary_successor_exponent (by omega) hp
  have sp : 0 < s := by
    by_contra hn
    have sz : s = 0 := by omega
    simp [sz] at hs
    omega
  have hd : 2 ∣ a+1 := hs ▸ dvd_pow_self 2 sp.ne'
  exact Nat.odd_iff.mpr (by omega)

/-- Above a=1, a valid one-prime extension satisfying the original H2
residue exclusions cannot itself admit another one-prime extension.
The second step does not even need the H2 residue exclusions. -/
theorem no_two_singleton_extensions {a d r d' r' : ℕ}
    (ha : 1 < a) (hd : 0 < d) (hr : r.Prime)
    (h3 : a%6 ≠ 3) (h5 : a%6 ≠ 5)
    (first : (2^(a+d)+1)*(r+1) = 2^d*(2^a+1)*r)
    (hd' : 0 < d') (hr' : r'.Prime)
    (second : (2^((a+d)+d')+1)*(r'+1) =
      2^d'*(2^(a+d)+1)*r') : False := by
  obtain ⟨d1, rform⟩ := singleton_extension_under_residue_filters ha hd hr h3 h5 first
  subst d
  have aodd : Odd a := prime_next_binary_source_forces_odd (by omega) (rform ▸ hr)
  have anext : Even (a+1) := aodd.add_one
  have nextodd : Odd (a+1) := by
    rcases singleton_extension_classification hd' second with ⟨_, hrform⟩ | ⟨_, ho, _⟩
    · exact prime_next_binary_source_forces_odd (by omega) (hrform ▸ hr')
    · exact ho
  exact (Nat.not_even_iff_odd.mpr nextodd) anext

/-- Exact cancellation of the unchanged odd components. This lemma requires
no unchecked graph construction and not even primality of P's members. -/
theorem singleton_identity_of_exact_balances {a e d r : ℕ} {P : Finset ℕ}
    (fresh : r ∉ P)
    (old : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (new : (2^(a+d)+1)*(5^e+1)*(∏ p ∈ insert r P, (p+1)) =
      2^((a+d)+1)*5^e*∏ p ∈ insert r P, p) :
    (2^(a+d)+1)*(r+1) = 2^d*(2^a+1)*r := by
  let B := (5^e+1)*(∏ p ∈ P, (p+1))
  have bp : 0 < B := by
    dsimp [B]
    exact Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos (by intros; omega))
  apply Nat.mul_right_cancel bp
  calc
    ((2^(a+d)+1)*(r+1))*B =
        (2^(a+d)+1)*(5^e+1)*((r+1)*(∏ p ∈ P, (p+1))) := by dsimp [B]; ring
    _ = 2^((a+d)+1)*5^e*(r*∏ p ∈ P, p) := by
      simpa only [Finset.prod_insert fresh] using new
    _ = 2^d*r*(2^(a+1)*5^e*∏ p ∈ P, p) := by
      rw [show (a+d)+1 = (a+1)+d by omega, pow_add]
      ring
    _ = 2^d*r*((2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1))) := by rw [old]
    _ = (2^d*(2^a+1)*r)*B := by dsimp [B]; ring

/-- Conversely, the exact numerical replacement identity preserves the full
balance, provided the new prime label is not already in the old support. -/
theorem exact_balance_of_singleton_identity {a e d r : ℕ} {P : Finset ℕ}
    (fresh : r ∉ P)
    (old : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (identity : (2^(a+d)+1)*(r+1) = 2^d*(2^a+1)*r) :
    (2^(a+d)+1)*(5^e+1)*(∏ p ∈ insert r P, (p+1)) =
      2^((a+d)+1)*5^e*∏ p ∈ insert r P, p := by
  simp only [Finset.prod_insert fresh]
  calc
    (2^(a+d)+1)*(5^e+1)*((r+1)*(∏ p ∈ P, (p+1))) =
        ((2^(a+d)+1)*(r+1))*((5^e+1)*(∏ p ∈ P, (p+1))) := by ring
    _ = (2^d*(2^a+1)*r)*((5^e+1)*(∏ p ∈ P, (p+1))) := by rw [identity]
    _ = 2^d*r*((2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1))) := by ring
    _ = 2^d*r*(2^(a+1)*5^e*∏ p ∈ P, p) := by rw [old]
    _ = 2^((a+d)+1)*5^e*(r*∏ p ∈ P, p) := by
      rw [show (a+d)+1 = (a+1)+d by omega, pow_add]
      ring

/-- From the actual old and new balances, the H2 residue filters force
the only possible one-prime replacement to be the Fermat-type d=1 step. -/
theorem singleton_from_balances_under_filters {a e d r : ℕ} {P : Finset ℕ}
    (ha : 1 < a) (hd : 0 < d) (hr : r.Prime) (fresh : r ∉ P)
    (h3 : a%6 ≠ 3) (h5 : a%6 ≠ 5)
    (old : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (new : (2^(a+d)+1)*(5^e+1)*(∏ p ∈ insert r P, (p+1)) =
      2^((a+d)+1)*5^e*∏ p ∈ insert r P, p) :
    d = 1 ∧ r = 2^(a+1)+1 :=
  singleton_extension_under_residue_filters ha hd hr h3 h5
    (singleton_identity_of_exact_balances fresh old new)

/-- Two consecutive fixed-e one-prime additions are impossible starting
from the stated H2 residue filters. All three full balances are inputs. -/
theorem no_two_singletons_from_balances {a e d r d' r' : ℕ} {P : Finset ℕ}
    (ha : 1 < a) (hd : 0 < d) (hr : r.Prime) (fresh : r ∉ P)
    (h3 : a%6 ≠ 3) (h5 : a%6 ≠ 5)
    (hd' : 0 < d') (hr' : r'.Prime) (fresh' : r' ∉ insert r P)
    (old : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (middle : (2^(a+d)+1)*(5^e+1)*(∏ p ∈ insert r P, (p+1)) =
      2^((a+d)+1)*5^e*∏ p ∈ insert r P, p)
    (last : (2^((a+d)+d')+1)*(5^e+1)*(∏ p ∈ insert r' (insert r P), (p+1)) =
      2^((a+d)+d'+1)*5^e*∏ p ∈ insert r' (insert r P), p) : False :=
  no_two_singleton_extensions ha hd hr h3 h5
    (singleton_identity_of_exact_balances fresh old middle) hd' hr'
    (singleton_identity_of_exact_balances fresh' middle last)

#print axioms singleton_extension_classification
#print axioms binary_step_identity
#print axioms singleton_extension_under_residue_filters
#print axioms prime_binary_successor_exponent
#print axioms no_two_singleton_extensions
#print axioms exact_balance_of_singleton_identity
#print axioms singleton_from_balances_under_filters
#print axioms no_two_singletons_from_balances

end Erdos1052SingleExtension
