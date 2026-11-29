import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# No increasing prime orbit of an affine map with power-of-two slope

This is the finite-field obstruction used in the mathematical proof that the
abundancy product of one infinite prime chain is irrational.  The analytic
convergence and eventually periodic binary expansion steps are not formalized
in this file.  This auxiliary theorem does not settle Erdős 1052 or H2.
-/

namespace Erdos1052PrimeChain

/-- A strictly increasing sequence of odd primes cannot follow one fixed
affine recurrence with a power-of-two multiplier.  This applies to the
subsequence obtained from a periodic block of prime-chain transitions. -/
theorem no_increasing_prime_affine_orbit
    (u : ℕ → ℕ) (D C : ℕ)
    (hprime : ∀ n, (u n).Prime)
    (hodd : u 0 ≠ 2)
    (hinc : StrictMono u)
    (hrec : ∀ n, u (n+1) + C = 2^D * u n) : False := by
  let q : ℕ := u 0
  have hq : q.Prime := hprime 0
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hzero
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
    have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd
    exact hodd heq
  have hpow : (2 : ZMod q)^D ≠ 0 := pow_ne_zero D htwo
  let f : ZMod q → ZMod q := fun x => (2 : ZMod q)^D * x - (C : ZMod q)
  have hf : Function.Injective f := by
    intro x y hxy
    apply mul_left_cancel₀ hpow
    exact sub_left_injective hxy
  have hperiod := hf.mem_periodicPts (0 : ZMod q)
  obtain ⟨n, hn, hreturn⟩ := hperiod
  have hiter : ∀ j : ℕ, f^[j] (0 : ZMod q) = (u j : ZMod q) := by
    intro j
    induction j with
    | zero => simp only [Function.iterate_zero, id_eq, q, ZMod.natCast_self]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      change (2 : ZMod q)^D * (u j : ZMod q) - (C : ZMod q) =
        (u (j+1) : ZMod q)
      have hr := congrArg (fun x : ℕ => (x : ZMod q)) (hrec j)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      exact (eq_sub_iff_add_eq.mpr hr).symm
  have hzero : (u n : ZMod q) = 0 := by
    rw [← hiter]
    exact hreturn
  have hdiv : q ∣ u n := (ZMod.natCast_eq_zero_iff (u n) q).mp hzero
  have heq : q = u n := (Nat.prime_dvd_prime_iff_eq hq (hprime n)).mp hdiv
  have hlt : q < u n := hinc hn
  exact (ne_of_lt hlt) heq

#print axioms no_increasing_prime_affine_orbit

end Erdos1052PrimeChain
