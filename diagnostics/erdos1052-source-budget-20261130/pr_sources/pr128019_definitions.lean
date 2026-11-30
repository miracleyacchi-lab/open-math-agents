import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R33 of Erdős Problem 1052

/-!
# Gauss–Euler Complete Octadic Cyclotomic Classification of `1 + 2 ^ v_2(n)` (`R33`)

We reduce Erdős Problem 1052 via the **complete modulo-`8` cyclotomic classification of prime
divisors of `1 + 2 ^ a`** derived from `ℤ[x] / (x ^ 4 + 1)` and the three supplements to Quadratic
Reciprocity (`-1`, `2`, and `-2`):

1. **Complete Octadic Classification of `1 + 2 ^ v_2(n)` (`H1`)**:
   - **(Three-Class Cyclotomic Law)**: for every `a ≥ 1` and every prime `r ∣ 1 + 2 ^ a`:
     1. `r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5`;
     2. `r % 8 = 3 → a % 2 = 1`;
     3. `r % 8 = 5 → a % 4 = 2`;
     4. `4 ∣ a → r % 8 = 1` (via `(x ^ 3 - x) ^ 2 = 2` and `(x ^ 3 + x) ^ 2 = -2` at `x = 2 ^ (a / 4)`);
   - **(Induced Valuation Isolation when `4 ∣ v_2(n)`)**: for every unitary-balanced `n > 0` with
     `1 ≤ n.factorization 2` and `4 ∣ n.factorization 2`, every prime `q ≠ 2` with `q % 8 ≠ 1`
     receives **zero** dyadic contribution (`¬ q ∣ 1 + 2 ^ n.factorization 2`) and satisfies
     `n.factorization q = ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization q`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & Octadic Cyclotomic Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to unitary perfect numbers governed by the complete octadic cyclotomic laws.
-/

namespace OMA.R_Erdos1052_erdos_1052_R33

open Finset
open scoped BigOperators

/-- Complete modulo-`8` classification of prime divisors of `1 + 2 ^ a` (`a ≥ 1`) and exact odd-only
valuation conservation for all primes `q ≢ 1 (mod 8)` whenever `4 ∣ n.factorization 2`. -/
def H1 : Prop :=
  (∀ a r : ℕ, 1 ≤ a → r.Prime → r ∣ 1 + 2 ^ a →
    (r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5) ∧
    (r % 8 = 3 → a % 2 = 1) ∧
    (r % 8 = 5 → a % 4 = 2) ∧
    (4 ∣ a → r % 8 = 1)) ∧
  (∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q % 8 ≠ 1 →
      ¬ q ∣ 1 + 2 ^ n.factorization 2 ∧
      n.factorization q =
        ∑ p ∈ (n.primeFactors.erase 2).erase q,
          (1 + p ^ n.factorization p).factorization q)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n`, equipped with the complete octadic cyclotomic classification of `1 + 2 ^ v_2(n)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 →
      (r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5) ∧
      (r % 8 = 3 → (n.factorization 2) % 2 = 1) ∧
      (r % 8 = 5 → (n.factorization 2) % 4 = 2) ∧
      (4 ∣ n.factorization 2 → r % 8 = 1)) →
    (4 ∣ n.factorization 2 →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q % 8 ≠ 1 →
        n.factorization q =
          ∑ p ∈ (n.primeFactors.erase 2).erase q,
            (1 + p ^ n.factorization p).factorization q) →
    padicValNat 2 n ≤ A

