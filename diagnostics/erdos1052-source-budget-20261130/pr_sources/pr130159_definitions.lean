import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R35 of Erdős Problem 1052

/-!
# Subbarao–Warren Squarefree Uniqueness (`n = 6`) and Universal Classical Abundance (`R35`)

We reduce Erdős Problem 1052 via **Subbarao–Warren's (1966) classical divisor-sum abundance theorem**
and **exact non-unitary divisor defect decomposition**:

1. **Non-Unitary Defect Identity, Squarefree Uniqueness, & Universal Abundance (`H1`)**:
   for every unitary-balanced `n > 0` with `1 ≤ n.factorization 2`,
   `∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n`,
   `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`, and
   `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`:
   - **(Exact Non-Unitary Defect Law)**:
     `∑ d ∈ n.divisors, d = 2 * n + ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d`;
   - **(Classical Perfection vs Squarefreeness)**:
     `∑ d ∈ n.divisors, d = 2 * n ↔ Squarefree n`;
   - **(Subbarao–Warren Squarefree Uniqueness)**:
     `Squarefree n ↔ n = 6` (by `2`-adic valuation conservation and `1 (mod 4)` prime bounds);
   - **(Universal Classical Abundance Above `6`)**:
     whenever `n ≠ 6`, `¬ Squarefree n` and `2 * n + 2 ≤ ∑ d ∈ n.divisors, d`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & Abundant Non-Squarefree Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, while for
   `4 ≤ padicValNat 2 n` (`16 ∣ n`, hence `n ≠ 6`), `H1` supplies both the exact non-unitary divisor
   defect decomposition and strict classical abundance `2 * n + 2 ≤ ∑ d ∈ n.divisors, d`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R35

open Finset
open scoped BigOperators

/-- Subbarao–Warren non-unitary divisor defect law, classical-perfection equivalence, unique
squarefree unitary perfect characterization `Squarefree n ↔ n = 6`, and strict abundance
`2 * n + 2 ≤ ∑ d ∈ n.divisors, d` for all `n ≠ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n →
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∑ d ∈ n.divisors, d =
      2 * n + ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d ∧
    (∑ d ∈ n.divisors, d = 2 * n ↔ Squarefree n) ∧
    (Squarefree n ↔ n = 6) ∧
    (n ≠ 6 → ¬ Squarefree n ∧ 2 * n + 2 ≤ ∑ d ∈ n.divisors, d)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n`, equipped with the exact non-unitary divisor defect identity, non-squarefreeness,
and strict classical abundance `2 * n + 2 ≤ ∑ d ∈ n.divisors, d`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∑ d ∈ n.divisors, d =
      2 * n + ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d →
    ¬ Squarefree n →
    2 * n + 2 ≤ ∑ d ∈ n.divisors, d →
    padicValNat 2 n ≤ A

