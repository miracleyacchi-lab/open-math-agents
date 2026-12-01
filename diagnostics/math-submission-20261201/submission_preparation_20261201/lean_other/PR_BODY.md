## Purpose

Recover completed auxiliary Lean lemmas from earlier Friedland tensor research, compile them against the pinned environment, and make the verified scope reproducible.

## Changes

This unit contains five modules and ten checked theorem declarations:

- Nonzero complex specialization of a finite polynomial matrix that is injective at zero.
- An exact integer right inverse for the fixed `2×2×3` arm gadget's `12×12` matrix, and complex surjectivity.
- The arithmetic prime-family covering of every first-axis dimension `a≥5`, its balance identity, and the resulting abstract predicate implication.
- Surjectivity of a base map together with any finite number of surjective product blocks.
- The balanced-grid ceiling identity and the independent `d=7` and `d=11` arithmetic statements extracted from incomplete family templates.

Recovered source files remain unchanged. The four copied complete candidates retain their theorem statements. Narrow imports and strict implicit-variable settings were added. The matrix coordinate proof uses a single quantifier over `Fin 12 × Fin 12` to address a nested decidability synthesis issue; it retains `decide +kernel` and the original integer data.

## Verification

All five modules passed a fresh build with Lean `4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with warnings treated as errors. Every theorem was audited; only `propext`, `Classical.choice`, and `Quot.sound` occur. `verify.py` reproduces the build, and `SOURCE_MAP.json` records provenance and exact source changes.

Successful verification record: `verification/20261201T020925Z/verification.json`.

## Scope

This is a collection of supporting lemmas. It does not establish the derivative/stacked-map perturbation bridge, actual tensor block identification, universal odd/even grid witnesses, the complete D7/D11 family templates, or the full Friedland conjecture. The broader paper constructions remain separate proof obligations as described in the README.

Local kernel acceptance is established. Official repository CI acceptance is not claimed by this record.
