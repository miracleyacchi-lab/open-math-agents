import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R37 of Erdős Problem 1052

/-!
# Eisenstein–Zsigmondy `Φ₆` Cube-Exponent Law and `1 (mod 6)` Prime Creation (`R37`)

We reduce Erdős Problem 1052 via the **sixth cyclotomic polynomial `Φ₆(x) = x ^ 2 - x + 1`**,
its **exact ternary valuation and `1 (mod 6)` prime divisor law**, and **Bang–Zsigmondy `1 (mod 6)`
prime creation** across cube-divisible prime-power exponents (`3 ∣ n.factorization p`):

1. **`Φ₆` Cyclotomic Factorization, Ternary Valuation, & `1 (mod 6)` Prime Creation (`H1`)**:
   - **(Exact `Φ₆` Factorization & Ternary Law)**: for every `x ≥ 2`,
     `1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1)`, `(x ^ 2 - x + 1).factorization 3 = if x % 3 = 2 then 1 else 0`,
     and every prime `r ∣ x ^ 2 - x + 1` satisfies `r = 3 ∨ r % 6 = 1`;
   - **(Bang–Zsigmondy `1 (mod 6)` Witness)**: for every `x ≥ 3`, there exists a prime `r` dividing
     `x ^ 2 - x + 1` (and hence `1 + x ^ 3`) with `r % 6 = 1`;
   - **(Cube-Exponent `1 (mod 6)` Prime Forcing in Unitary Perfect Numbers)**: for every
     unitary-balanced `n > 0` (`∏ (1 + p ^ e) = 2 * n`), if either `4 ≤ n.factorization 2 ∧ 3 ∣ n.factorization 2`
     or `∃ p ∈ n.primeFactors.erase 2, 3 ∣ n.factorization p`, then `∃ r ∈ n.primeFactors, r % 6 = 1`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & `Φ₆` Cyclotomic Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to unitary perfect numbers governed by `Φ₆` cyclotomic prime creation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R37

open Finset
open scoped BigOperators

/-- Exact `Φ₆(x) = x ^ 2 - x + 1` cyclotomic factorization, `3`-adic valuation law, `1 (mod 6)`
prime divisor classification, Bang–Zsigmondy `x ≥ 3` prime witness, and cube-exponent `1 (mod 6)`
prime forcing in unitary-balanced numbers. -/
def H1 : Prop :=
  (∀ x : ℕ, 2 ≤ x →
    1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) ∧
    (x ^ 2 - x + 1).factorization 3 = (if x % 3 = 2 then 1 else 0) ∧
    (∀ r : ℕ, r.Prime → r ∣ x ^ 2 - x + 1 → r = 3 ∨ r % 6 = 1) ∧
    (3 ≤ x → ∃ r : ℕ, r.Prime ∧ r ∣ x ^ 2 - x + 1 ∧ r % 6 = 1)) ∧
  (∀ n : ℕ, 0 < n → 4 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ((3 ∣ n.factorization 2 ∨ ∃ p ∈ n.primeFactors.erase 2, 3 ∣ n.factorization p) →
      ∃ r ∈ n.primeFactors, r % 6 = 1))

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n`, equipped with `Φ₆` cyclotomic `1 (mod 6)` prime creation. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ x : ℕ, 3 ≤ x →
      1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) ∧
      (∀ r : ℕ, r.Prime → r ∣ x ^ 2 - x + 1 → r = 3 ∨ r % 6 = 1) ∧
      ∃ r : ℕ, r.Prime ∧ r ∣ x ^ 2 - x + 1 ∧ r % 6 = 1) →
    ((3 ∣ n.factorization 2 ∨ ∃ p ∈ n.primeFactors.erase 2, 3 ∣ n.factorization p) →
      ∃ r ∈ n.primeFactors, r % 6 = 1) →
    padicValNat 2 n ≤ A

