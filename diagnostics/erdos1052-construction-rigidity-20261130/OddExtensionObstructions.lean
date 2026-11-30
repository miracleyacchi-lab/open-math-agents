/- SPDX-License-Identifier: Apache-2.0 -/
import NeutralBridge
import UpstreamNeutralClassification

/-!
# Consequences for actual solutions of fixed-five-exponent extension

The deep classification used here is existing work, by @itsrainingmani in
PR #78561 (and #77170), using @Pixelstorm44's cubic obstruction, PR #64923.
The new bridge supplies every neutral-extension assumption from the two
original integer balances. These consequences do not prove finiteness of
all exponents: odd divisibility has infinite antichains.
-/

namespace Erdos1052Construction

open scoped BigOperators

theorem odd_multiplier_classified {a e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (ho : Odd m)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) :
    m.Prime ∧ Odd m ∧ m ∣ a ∧
      ∀ r : ℕ, r.Prime → Odd r → r ∣ a → r = m := by
  exact NeutralExtension.unconditional_unique_multiplier ha hm ho
    (neutral_of_balance_of_odd_multiplier hP hQ E1 E2 ho)

theorem odd_multiplier_not_three {a e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (ho : Odd m)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) : ¬ 3 ∣ m := by
  exact NeutralExtension.no_three_multiplier ha ho
    (neutral_of_balance_of_odd_multiplier hP hQ E1 E2 ho)

theorem forced_primes_of_odd_extension {a e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (ho : Odd m)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) :
    (a+1).Prime ∧ (2^(a+2)-3 : ℕ).Prime := by
  have hm3 : 3 ≤ m := by obtain ⟨k,hk⟩ := ho; omega
  have ham : 3*a ≤ a*m := by nlinarith
  exact NeutralExtension.forced_pair ha ham
    (neutral_of_balance_of_odd_multiplier hP hQ E1 E2 ho)

/-- Evenness of the base is necessary, without any residue filters. -/
theorem base_even_of_odd_extension {a e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (ho : Odd m)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) : Even a := by
  have hp := (forced_primes_of_odd_extension ha hm ho hP hQ E1 E2).1
  rcases hp.eq_two_or_odd' with htwo | ⟨k,hk⟩
  · omega
  · exact ⟨k, by omega⟩

/-- Two actual balances whose binary exponents have a proper odd composite
ratio are impossible. A middle solution is not even needed. -/
theorem no_composite_odd_extension {a e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (ho : Odd m) (hc : ¬ m.Prime)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) : False :=
  hc (odd_multiplier_classified ha hm ho hP hQ E1 E2).1

/-- In particular, no two successive proper odd-multiple steps can occur. -/
theorem no_two_successive_odd_steps {a e m n : ℕ} {P R : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (hn : 1 < n) (om : Odd m) (on : Odd n)
    (hP : OrdinarySupport P) (hR : OrdinarySupport R)
    (E1 : ExactBalance a e P) (E3 : ExactBalance ((a*m)*n) e R) : False := by
  have large : 1 < m*n := by nlinarith
  have composite : ¬ (m*n).Prime := by
    intro h
    rcases Nat.prime_mul_iff.mp h with h | h <;> omega
  apply no_composite_odd_extension ha large (om.mul on) composite hP hR E1
  simpa only [Nat.mul_assoc] using E3

/-- At most one proper odd multiplier is possible from a given base, even
when the two new ordinary-prime supports are unrelated a priori. -/
theorem odd_extension_multiplier_unique {a e m n : ℕ} {P Q R : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (hn : 1 < n) (om : Odd m) (on : Odd n)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q) (hR : OrdinarySupport R)
    (E1 : ExactBalance a e P)
    (E2 : ExactBalance (a*m) e Q) (E3 : ExactBalance (a*n) e R) : m = n := by
  have cm := odd_multiplier_classified ha hm om hP hQ E1 E2
  have cn := odd_multiplier_classified ha hn on hP hR E1 E3
  exact (cm.2.2.2 n cn.1 cn.2.1 cn.2.2.1).symm

/-- Bases divisible by three cannot start any such proper odd extension. -/
theorem no_odd_extension_of_three_dvd_base {a e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (ho : Odd m) (h3 : 3 ∣ a)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) : False := by
  have cls := odd_multiplier_classified ha hm ho hP hQ E1 E2
  have eq : 3 = m := cls.2.2.2 3 (by decide) (by decide) h3
  exact odd_multiplier_not_three ha ho hP hQ E1 E2 (eq ▸ Nat.dvd_refl 3)

theorem no_odd_extension_of_power_two_base {s e m : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ 2^s) (hm : 1 < m) (ho : Odd m)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance (2^s) e P)
    (E2 : ExactBalance ((2^s)*m) e Q) : False := by
  have cls := odd_multiplier_classified ha hm ho hP hQ E1 E2
  have hd : m ∣ 2 := cls.1.dvd_of_dvd_pow cls.2.2.1
  have eq : m = 2 := (Nat.prime_dvd_prime_iff_eq cls.1 Nat.prime_two).mp hd
  obtain ⟨k,hk⟩ := ho
  omega

theorem no_odd_extension_of_two_odd_prime_divisors
    {a e m r s : ℕ} {P Q : Finset ℕ}
    (ha : 5 ≤ a) (hm : 1 < m) (ho : Odd m)
    (hr : r.Prime) (hs : s.Prime) (orr : Odd r) (ors : Odd s)
    (hra : r ∣ a) (hsa : s ∣ a) (hne : r ≠ s)
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q) : False := by
  have cls := odd_multiplier_classified ha hm ho hP hQ E1 E2
  exact hne ((cls.2.2.2 r hr orr hra).trans (cls.2.2.2 s hs ors hsa).symm)

#print axioms odd_multiplier_classified
#print axioms odd_multiplier_not_three
#print axioms forced_primes_of_odd_extension
#print axioms base_even_of_odd_extension
#print axioms no_composite_odd_extension
#print axioms no_two_successive_odd_steps
#print axioms odd_extension_multiplier_unique
#print axioms no_odd_extension_of_three_dvd_base
#print axioms no_odd_extension_of_power_two_base
#print axioms no_odd_extension_of_two_odd_prime_divisors

end Erdos1052Construction
