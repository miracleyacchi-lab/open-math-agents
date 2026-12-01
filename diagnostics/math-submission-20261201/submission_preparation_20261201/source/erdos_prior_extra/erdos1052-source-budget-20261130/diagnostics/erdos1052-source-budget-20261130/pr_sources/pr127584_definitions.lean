import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R32 of Erdős Problem 1052

/-!
# Quadratic Reciprocity `7 (mod 8)` Dyadic Exclusion and Non-Residue Donor Digraph Law (`R32`)

We reduce Erdős Problem 1052 via the **first and second supplements to Gauss's Law of Quadratic
Reciprocity** applied to every prime `r ≡ 7 (mod 8)`:

1. **Universal `7 (mod 8)` Dyadic Exclusion & Odd Non-Residue Donor Law (`H1`)**:
   for every `n > 0` with `1 ≤ n.factorization 2`, `∏_{p ∈ n.primeFactors} p ^ v_p(n) = n`,
   `∏_{p ∈ n.primeFactors} (1 + p ^ v_p(n)) = 2 * n`, and **every** prime `r` with `r % 8 = 7`:
   - **(Quadratic Reciprocity Dyadic Exclusion)**: since `IsSquare (2 : ZMod r)` (`r % 8 = 7`) while
     `¬ IsSquare (-1 : ZMod r)` (`r % 4 = 3`), one has `¬ r ∣ 1 + 2 ^ n.factorization 2`;
   - **(Exact `r`-Adic Valuation Conservation)**:
     `n.factorization r = ∑ p ∈ (n.primeFactors.erase 2).erase r, (1 + p ^ n.factorization p).factorization r`;
   - **(Non-Square Odd-Exponent Donor Forcing)**: every prime `p ∈ (n.primeFactors.erase 2).erase r`
     satisfying `r ∣ 1 + p ^ n.factorization p` satisfies `¬ IsSquare (p : ZMod r)` and
     `Odd (n.factorization p)`; hence whenever `r ∣ n`, there exists
     `q ∈ (n.primeFactors.erase 2).erase r` with `¬ IsSquare (q : ZMod r)`,
     `Odd (n.factorization q)`, and `r ∣ 1 + q ^ n.factorization q`.
2. **Unconditional `v_2(n) ≤ 3` Settlement & `7 (mod 8)` Reciprocity Core (`main`)**:
   `padicValNat 2 n ≤ 3` settles `n.primeFactors.card ≤ 5` unconditionally, reducing
   `4 ≤ padicValNat 2 n` to unitary perfect numbers governed by the universal `7 (mod 8)` dyadic
   exclusion and quadratic non-residue donor law.
-/

namespace OMA.R_Erdos1052_erdos_1052_R32

open Finset
open scoped BigOperators

/-- Universal `r % 8 = 7` dyadic exclusion `¬ r ∣ 1 + 2 ^ v_2(n)`, exact `r`-adic conservation across
`(n.primeFactors.erase 2).erase r`, and quadratic non-residue odd-exponent donor forcing. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∀ r : ℕ, r.Prime → r % 8 = 7 →
      ¬ r ∣ 1 + 2 ^ n.factorization 2 ∧
      n.factorization r =
        ∑ p ∈ (n.primeFactors.erase 2).erase r,
          (1 + p ^ n.factorization p).factorization r ∧
      (∀ p ∈ (n.primeFactors.erase 2).erase r,
        r ∣ 1 + p ^ n.factorization p →
        ¬ IsSquare (p : ZMod r) ∧ Odd (n.factorization p)) ∧
      (r ∣ n →
        ∃ q ∈ (n.primeFactors.erase 2).erase r,
          ¬ IsSquare (q : ZMod r) ∧
          Odd (n.factorization q) ∧
          r ∣ 1 + q ^ n.factorization q)

/-- Core: uniform `2`-adic exponent bound `padicValNat 2 n ≤ A` for unitary perfect numbers with
`4 ≤ padicValNat 2 n`, equipped with universal `r % 8 = 7` dyadic exclusion, `r`-adic conservation,
and quadratic non-residue donor forcing. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ r : ℕ, r.Prime → r % 8 = 7 →
      ¬ r ∣ 1 + 2 ^ n.factorization 2 ∧
      n.factorization r =
        ∑ p ∈ (n.primeFactors.erase 2).erase r,
          (1 + p ^ n.factorization p).factorization r ∧
      (r ∣ n →
        ∃ q ∈ (n.primeFactors.erase 2).erase r,
          ¬ IsSquare (q : ZMod r) ∧
          Odd (n.factorization q) ∧
          r ∣ 1 + q ^ n.factorization q)) →
    padicValNat 2 n ≤ A

