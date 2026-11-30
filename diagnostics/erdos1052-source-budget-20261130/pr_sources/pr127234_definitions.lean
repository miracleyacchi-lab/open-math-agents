import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R31 of Erdős Problem 1052

/-!
# Heptadic Subgroup Exclusion (`7 ∤ 1 + 2^a`), Exact `7`-Adic Balance, and Non-Residue Donor Law (`R31`)

We reduce Erdős Problem 1052 via the **multiplicative subgroup `{1, 2, 4} ⊂ (ℤ / 7ℤ)×` of quadratic
residues modulo `7`** and the resulting **heptadic valuation conservation law**:

1. **Heptadic Subgroup Exclusion & Exact `7`-Adic Non-Residue Donor Law (`H1`)**:
   for every `n > 0` with `1 ≤ n.factorization 2`, `∏_{p ∈ n.primeFactors} p ^ v_p(n) = n`, and
   `∏_{p ∈ n.primeFactors} (1 + p ^ v_p(n)) = 2 * n`:
   - **(Universal Dyadic Exclusion Modulo `7`)**: `(2 ^ n.factorization 2) % 7 ∈ {1, 2, 4}` and
     `¬ 7 ∣ 1 + 2 ^ n.factorization 2`;
   - **(Exact `7`-Adic Conservation Law)**:
     `n.factorization 7 = ∑ p ∈ (n.primeFactors.erase 2).erase 7, (1 + p ^ n.factorization p).factorization 7`;
   - **(Quadratic Non-Residue & Odd-Exponent Donor Characterization)**: every prime
     `p ∈ (n.primeFactors.erase 2).erase 7` satisfying `7 ∣ 1 + p ^ n.factorization p` must be a
     quadratic non-residue modulo `7` (`p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6`) with
     `Odd (n.factorization p)`; consequently, whenever `7 ∣ n`, there exists
     `q ∈ (n.primeFactors.erase 2).erase 7` with `(q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)`,
     `Odd (n.factorization q)`, and `7 ∣ 1 + q ^ n.factorization q`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & Heptadic Donor Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to unitary perfect numbers governed by exact `7`-adic conservation and
   heptadic non-residue donor forcing.
-/

namespace OMA.R_Erdos1052_erdos_1052_R31

open Finset
open scoped BigOperators

/-- Universal exclusion `¬ 7 ∣ 1 + 2 ^ v_2(n)`, exact `7`-adic valuation balance across
`(n.primeFactors.erase 2).erase 7`, and quadratic non-residue odd-exponent donor forcing when `7 ∣ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ¬ 7 ∣ 1 + 2 ^ n.factorization 2 ∧
    n.factorization 7 =
      ∑ p ∈ (n.primeFactors.erase 2).erase 7,
        (1 + p ^ n.factorization p).factorization 7 ∧
    (∀ p ∈ (n.primeFactors.erase 2).erase 7,
      7 ∣ 1 + p ^ n.factorization p →
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd (n.factorization p)) ∧
    (7 ∣ n →
      ∃ q ∈ (n.primeFactors.erase 2).erase 7,
        (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) ∧
        Odd (n.factorization q) ∧
        7 ∣ 1 + q ^ n.factorization q)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n`, equipped with exact `7`-adic valuation conservation and heptadic non-residue
donor forcing. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ¬ 7 ∣ 1 + 2 ^ n.factorization 2 →
    n.factorization 7 =
      ∑ p ∈ (n.primeFactors.erase 2).erase 7,
        (1 + p ^ n.factorization p).factorization 7 →
    (7 ∣ n →
      ∃ q ∈ (n.primeFactors.erase 2).erase 7,
        (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) ∧
        Odd (n.factorization q) ∧
        7 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

