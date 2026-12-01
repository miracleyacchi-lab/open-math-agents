import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite prime prefix cannot equal the source-transfer target

The statement below is the finite stopping obstruction used in the
single-chain uniform-bound proof.  It applies to every nonempty finite
set of odd primes, without a bound on the primes or exponents.
It is an auxiliary statement, not the original Erdős 1052 H2 theorem.
-/

namespace Erdos1052FinitePrefix

/-- An odd prime factor of an odd prime's successor is smaller. -/
theorem successor_lt {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p+1) : q < p := by
  have hpOdd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqOdd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  obtain ⟨k, hk⟩ := hd
  have hpar : (p+1)%2 = k%2 := by
    calc
      (p+1)%2 = (q*k)%2 := congrArg (fun z : ℕ => z%2) hk
      _ = k%2 := by
        simp only [Nat.mul_mod, hqOdd, one_mul, Nat.mod_mod]
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    omega
  have hk2 : 2 ≤ k := by omega
  have hmul := Nat.mul_le_mul_left q hk2
  have hqpos := hq.two_le
  omega

/-- Clearing denominators, a finite product over odd primes cannot be a
power of five divided by a power of two.  The largest prime cannot be
supplied by any successor in the same finite set. -/
theorem finite_product_ne_transfer
    (P : Finset ℕ) (hne : P.Nonempty)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (b d : ℕ) :
    2^b * (∏ p ∈ P, (p+1)) ≠ 5^d * (∏ p ∈ P, p) := by
  intro E
  let q := P.max' hne
  have hqP : q ∈ P := Finset.max'_mem P hne
  have hqPrime : q.Prime := (hP q hqP).1
  have hq2 : q ≠ 2 := (hP q hqP).2
  have hqProd : q ∣ ∏ p ∈ P, p :=
    Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP
  have hqR : q ∣ 5^d * (∏ p ∈ P, p) := hqProd.mul_left (5^d)
  have hqL : q ∣ 2^b * (∏ p ∈ P, (p+1)) := by rw [E]; exact hqR
  rcases hqPrime.dvd_mul.mp hqL with htwo | hsucc
  · have hqTwo : q ∣ 2 := hqPrime.dvd_of_dvd_pow htwo
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp hqTwo)
  · obtain ⟨p, hpP, hqp⟩ :=
      (Prime.dvd_finsetProd_iff hqPrime.prime (fun p : ℕ => p+1)).mp hsucc
    have hlt : q < p := successor_lt (hP p hpP).1 (hP p hpP).2 hqPrime hq2 hqp
    have hmax : p ≤ q := Finset.le_max' P p hpP
    omega

#print axioms successor_lt
#print axioms finite_product_ne_transfer

end Erdos1052FinitePrefix
