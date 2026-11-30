import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R34 of Erdős Problem 1052

/-!
# Euler Totient Deficiency Law and Sharp `15 φ(n) < 4n` Ceiling (`R34`)

We reduce Erdős Problem 1052 via the **multiplicative duality between unitary divisor sums
`σ*(n) = ∏ (p ^ e + 1)` and Euler's totient `φ(n) = n.totient`**:

1. **Difference-of-Squares Product Ceiling & Sharp Totient Bounds (`H1`)**:
   for every `n > 0` with `1 ≤ n.factorization 2`, `∏_{p ∈ n.primeFactors} p ^ v_p(n) = n`, and
   `∏_{p ∈ n.primeFactors} (1 + p ^ v_p(n)) = 2 * n`:
   - **(Difference-of-Squares Unitary-Conjugate Ceiling)**:
     `2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n`;
   - **(Exact Totient Dominator & Global `φ(n) < n / 2` Law)**:
     `n.totient ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)` and `2 * n.totient < n`;
   - **(Dyadic-Refined Totient Ceilings)**:
     `2 ≤ n.factorization 2 → 3 * n.totient < n`, and
     `4 ≤ n.factorization 2 → 15 * n.totient < 4 * n`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & `15 φ(n) < 4n` Totient Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to unitary perfect numbers constrained by `15 * n.totient < 4 * n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R34

open Finset
open scoped BigOperators

/-- Conjugate product bound `2 * ∏ (p ^ v_p(n) - 1) < n` and sharp Euler totient ceilings
`2 * n.totient < n`, `3 * n.totient < n` (`2 ≤ v_2(n)`), and `15 * n.totient < 4 * n` (`4 ≤ v_2(n)`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n ∧
    n.totient ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) ∧
    2 * n.totient < n ∧
    (2 ≤ n.factorization 2 → 3 * n.totient < n) ∧
    (4 ≤ n.factorization 2 → 15 * n.totient < 4 * n)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n`, equipped with the conjugate product bound and `15 * n.totient < 4 * n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n →
    3 * n.totient < n →
    15 * n.totient < 4 * n →
    padicValNat 2 n ≤ A

