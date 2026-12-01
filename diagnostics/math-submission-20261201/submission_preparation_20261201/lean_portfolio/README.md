# Recovered elementary 5,8 coin lemmas

The original two statements and proofs from commit
`c16c425082d6522b6ca9aff7c50d3b5df12bbe26` now pass a fresh strict check under
Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
This is a formalized classical coin-representability fact; no new number-theory
discovery or Collatz theorem is claimed.

The only code changes are two narrow imports and explicit strict implicit-variable
settings. The recovered source remains untouched. Comments now describe the
statements themselves without claiming a checked enumeration of all obstructions.

## Exact statements

In namespace `OMA.Oeis153330`:

```lean
theorem five_eight_representable_of_ge (n : ℕ) (hn : 28 ≤ n) :
    ∃ x y : ℕ, n = 5*x + 8*y

theorem only_small_obstruction (v : ℤ)
    (hneg : ¬ ∃ x y : ℕ, v.natAbs = 5*x + 8*y) :
    v.natAbs < 28
```

The first uses the five residue classes modulo 5. The second is its direct
contrapositive for the absolute value of an integer. Neither theorem mentions
a Collatz trajectory or proves that a particular integer sequence avoids the
nonrepresentable values.

## Verification

- [Fresh verification.json](verification/20261201T022148Z/verification.json)
- [Module log](verification/20261201T022148Z/FiveEightCoinArithmetic.log)
- [Two-theorem axiom audit](verification/20261201T022148Z/AxiomAudit.log)
- [Source and changes](SOURCE_MAP.json)

Both the module and audit returned exit 0. Each theorem depends only on standard
Lean/Mathlib axioms. The compiler used `-j1`, `-DautoImplicit=false`,
`-DrelaxedAutoImplicit=false`, and `-DwarningAsError=true`.

From this directory:

```sh
python verify.py
```

The checker accepts `--mathlib PATH` and `--lean-bin PATH` for another installation,
checks the exact version and Mathlib revision, and creates a fresh output directory.
This records local validation, not official acceptance of an upstream submission.
