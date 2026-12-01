# Recovered rectangular-grid and circuit auxiliaries

## Purpose

Four recovered research files contained useful standalone tensor-decomposition
and circuit lemmas, alongside geometric obligations that remain separate.
This package makes the independent statements reproducible on the current
pinned Lean/Mathlib environment while preserving the original source files.

## Changes

- Check five rectangular-arm decomposition theorems, including explicit
  arbitrary-dimension base/extreme constructions and direct-sum assembly.
- Check four combined-arm circuit lemmas, retaining the omitted-index
  solvability hypotheses in the correction theorem.
- Check four dual/circuit arithmetic lemmas, retaining evaluated-basis
  injectivity and separation as hypotheses.
- Extract and check two independent statements from `MixedPencilBlocks`:
  a singleton coordinate decomposition and finite candidate arithmetic.
- Replace broad imports with the needed Mathlib imports and make only the
  documented proof compatibility/linter repairs. All 15 public statement
  headers match the original sources exactly.

## Verification

Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Four proof modules and 15 individually audited public declarations passed
with `autoImplicit=false`, `relaxedAutoImplicit=false`, and warnings as errors.
The separate audit reports only standard logical axioms.

Record: `verification/20261201T025745Z/verification.json`.
Reproduce from this directory with `python3 verify.py` or supply explicit
`--mathlib` and `--lean-bin` paths.

## Scope

These are reusable algebraic components. Concrete interpolation/basis
constructions, the original geometric rank connection, unfinished glue
templates, and `MixedPencilBlocks.variable_blocks` are not checked by this
package. No general Friedland theorem or new closed rank case is claimed.
Duplicate Vandermonde source is counted once; already-upstream rank results
are not resubmitted as new results. Local kernel verification does not claim
official repository CI acceptance.

## Provenance

Recovered commits and exact original/output hashes are in `SOURCE_MAP.json`.
The original source trees are unchanged. This package was prepared with
ChatGPT assistance; the scope and individual hypotheses are documented in
`README.md`.
