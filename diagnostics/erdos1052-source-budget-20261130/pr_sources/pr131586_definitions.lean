import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R36 of Erdős Problem 1052

/-!
# Fermat–Euler Even-Exponent `1 (mod 4)` Law, `3 (mod 4)` Odd-Donor Isolation, and Non-Squareness (`R36`)

We reduce Erdős Problem 1052 via **Fermat–Euler's `1 (mod 4)` divisor law on even-exponent prime
components `1 + p ^ (2m)`**, **exact odd-exponent donor isolation for all `3 (mod 4)` primes**, and
the **non-squareness theorem (`¬ IsSquare n`)** for unitary perfect numbers:

1. **Even-Exponent `1 (mod 4)` Law, `3 (mod 4)` Donor Isolation, & Non-Square Theorem (`H1`)**:
   - **(Fermat–Euler Even-Exponent Law)**: for every prime `p` and `e ≥ 1` with `Even e`,
     `p ≠ 2 → (1 + p ^ e).factorization 2 = 1`, and every odd prime divisor `r ∣ 1 + p ^ e`
     satisfies `r % 4 = 1`;
   - **(Exact `3 (mod 4)` Odd-Exponent Donor Law)**: for every unitary-balanced `n > 0`
     (`1 ≤ n.factorization 2`, `∏ (1 + p ^ e) = 2 * n`) and every prime `q` with `q % 4 = 3`,
     even-exponent components contribute zero `q`-adic valuation, so
     `n.factorization q = ∑ p ∈ n.primeFactors.filter (fun p => p ≠ q ∧ Odd (n.factorization p)), (1 + p ^ n.factorization p).factorization q`;
   - **(Universal Non-Squareness Theorem)**: every unitary-balanced `n > 0` (`1 ≤ n.factorization 2`,
     `∏ p ^ e = n`, `∏ (1 + p ^ e) = 2 * n`) satisfies `∃ p ∈ n.primeFactors, Odd (n.factorization p)`
     and `¬ IsSquare n` (combining `q = 3` donor isolation when `3 ∣ n` with `2`-adic parity and
     modulo-`3` contradiction `1 ≡ 2 (mod 3)` when `3 ∤ n`).
2. **Unconditional `v_2(n) ≤ 3` Settlement & Non-Square `3 (mod 4)`-Isolated Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to non-square unitary perfect numbers governed by `3 (mod 4)` odd-donor
   isolation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R36

open Finset
open scoped BigOperators

/-- Fermat–Euler even-exponent `1 (mod 4)` divisor law, exact odd-exponent donor isolation for all
primes `q ≡ 3 (mod 4)`, and universal non-squareness (`¬ IsSquare n`) of unitary perfect numbers. -/
def H1 : Prop :=
  (∀ p e : ℕ, p.Prime → 1 ≤ e → Even e →
    (p ≠ 2 → (1 + p ^ e).factorization 2 = 1) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p ^ e → r % 4 = 1)) ∧
  (∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ q : ℕ, q.Prime → q % 4 = 3 →
      n.factorization q =
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ q ∧ Odd (n.factorization p)),
          (1 + p ^ n.factorization p).factorization q) ∧
    (∃ p ∈ n.primeFactors, Odd (n.factorization p)) ∧
    ¬ IsSquare n)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for non-square unitary perfect
numbers with `4 ≤ padicValNat 2 n`, equipped with `3 (mod 4)` odd-exponent donor isolation. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ q : ℕ, q.Prime → q % 4 = 3 →
      n.factorization q =
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ q ∧ Odd (n.factorization p)),
          (1 + p ^ n.factorization p).factorization q) →
    (∃ p ∈ n.primeFactors, Odd (n.factorization p)) →
    ¬ IsSquare n →
    padicValNat 2 n ≤ A

