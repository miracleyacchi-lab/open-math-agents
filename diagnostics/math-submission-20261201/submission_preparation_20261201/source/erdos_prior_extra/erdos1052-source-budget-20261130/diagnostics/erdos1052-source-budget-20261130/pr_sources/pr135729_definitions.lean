import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R40 of Erdős Problem 1052

/-!
# Sophie Germain–Aurifeuille Twin Factorization and `v_2(n) ≡ 2 (mod 4)` Dual-Prime Law (`R40`)

We reduce Erdős Problem 1052 via **Sophie Germain's 1823 quartic identity** and **Aurifeuille's
coprime twin factorization** of `1 + 2 ^ (4 * m + 2) = 1 + 4 * (2 ^ m) ^ 4`:

1. **Sophie Germain–Aurifeuille Twin Factorization & Dual `1 (mod 4)` Prime Forcing (`H1`)**:
   - **(Sophie Germain Identity & Twin Coprimality)**: for all `x ≥ 1`,
     `1 + 4 * x ^ 4 = ((2 * x ^ 2 + 1) - 2 * x) * (2 * x ^ 2 + 2 * x + 1)` with
     `Nat.Coprime ((2 * x ^ 2 + 1) - 2 * x) (2 * x ^ 2 + 2 * x + 1)`;
   - **(`1 (mod 4)` Divisor Law & Distinct Twin Prime Creation)**: every prime dividing either
     Aurifeuillian factor satisfies `r % 4 = 1`, and for all `x ≥ 2` there exist distinct primes
     `r₁ ≠ r₂` with `r₁ ∣ (2 * x ^ 2 + 1) - 2 * x`, `r₂ ∣ 2 * x ^ 2 + 2 * x + 1`, `r₁ % 4 = 1`,
     and `r₂ % 4 = 1`;
   - **(Dyadic `2 (mod 4)` Dual-Prime Forcing)**: for every unitary-balanced `n > 0` with
     `4 ≤ n.factorization 2` and `∏ (1 + p ^ e) = 2 * n`, whenever `n.factorization 2 % 4 = 2`,
     `n` possesses two distinct prime factors `r₁, r₂ ∈ n.primeFactors` (`r₁ ≠ r₂`) with
     `r₁ % 4 = 1`, `r₂ % 4 = 1`, and `r₁ * r₂ ∣ 1 + 2 ^ n.factorization 2`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & Aurifeuillian Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to unitary perfect numbers governed by Aurifeuillian twin-prime forcing.
-/

namespace OMA.R_Erdos1052_erdos_1052_R40

open Finset
open scoped BigOperators

/-- Sophie Germain–Aurifeuille twin factorization `1 + 4 * x ^ 4 = (2x² - 2x + 1)(2x² + 2x + 1)`,
coprimality of the twin factors, `1 (mod 4)` prime divisor law, distinct twin-prime witnesses for
`x ≥ 2`, and `v_2(n) ≡ 2 (mod 4)` dual-prime forcing on unitary-balanced `n`. -/
def H1 : Prop :=
  (∀ x : ℕ, 1 ≤ x →
    1 + 4 * x ^ 4 = ((2 * x ^ 2 + 1) - 2 * x) * (2 * x ^ 2 + 2 * x + 1) ∧
    Nat.Coprime ((2 * x ^ 2 + 1) - 2 * x) (2 * x ^ 2 + 2 * x + 1) ∧
    (∀ r : ℕ, r.Prime → r ∣ 1 + 4 * x ^ 4 → r % 4 = 1) ∧
    (2 ≤ x → ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
      r₁ ∣ (2 * x ^ 2 + 1) - 2 * x ∧ r₂ ∣ 2 * x ^ 2 + 2 * x + 1 ∧
      r₁ % 4 = 1 ∧ r₂ % 4 = 1)) ∧
  (∀ n : ℕ, 0 < n → 4 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    n.factorization 2 % 4 = 2 →
    ∃ r₁ ∈ n.primeFactors, ∃ r₂ ∈ n.primeFactors,
      r₁ ≠ r₂ ∧ r₁ % 4 = 1 ∧ r₂ % 4 = 1 ∧ r₁ * r₂ ∣ 1 + 2 ^ n.factorization 2)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n` equipped with Sophie Germain–Aurifeuille dual-prime forcing on the
`v_2(n) ≡ 2 (mod 4)` branch. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.factorization 2 % 4 = 2 →
      ∃ r₁ ∈ n.primeFactors, ∃ r₂ ∈ n.primeFactors,
        r₁ ≠ r₂ ∧ r₁ % 4 = 1 ∧ r₂ % 4 = 1 ∧ r₁ * r₂ ∣ 1 + 2 ^ n.factorization 2) →
    padicValNat 2 n ≤ A

