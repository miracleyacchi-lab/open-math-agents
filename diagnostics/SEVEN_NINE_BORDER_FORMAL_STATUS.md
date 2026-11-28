# Friedland 7×9 → 7×11 border: kernel-accepted finite certificate

**Status on 2026-11-29 JST:** finite border matrix arithmetic, entire GF(2) inverse matrix identity, and the induced complex surjectivity have **all been Lean-kernel checked**, standard axioms only. This is an auxiliary finite result; it does **not** yet prove the full upstream `SixSliceTensor.Border` predicate, its `grow` consequence, or Friedland's unbounded conjecture.

## Exact mathematical result and evidence

File: [SevenNineComplexBorderSurj.lean](./SevenNineComplexBorderSurj.lean)

The explicit 25 base points are identical to the seven-nine 144-bit full-rank witness from the fork's verified 7×9 finite proof chain (upstream [PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794)). Seven additional tensor rank-one points have the literal packed coordinate words:
- X: [125, 70, 95, 111, 88, 89, 126]
- Y: [1291, 138, 169, 630, 1998, 1597, 1387]
- Z: [1474, 1246, 73, 259, 427, 1677, 1361]

The 280 rows enumerate all tensor entries with at least one of the two long-axis coordinates in the **new** 2-dimensional block. There are 203 new-point variations (7 × (7+11+11)) and 100 old-point cross variations (25 × 2 × 2), total 303 columns.

The following theorem chain has been pinned-Lean compiled, with axiom reports exactly from `propext`, `Classical.choice`, `Quot.sound` or subsets:

1. `all_tangent_columns_match`: all 303×280 packed bits coincide with the 0/1 factor-derived tangent matrix.
2. `inverse_all`: 280 explicit packed GF(2) basis-column identities.
3. `filtered_xor_sum`: arbitrary XOR-column parity equals the GF(2) linear sum (generic theorem).
4. `all_mod2_matrix`: entire `actualA * proposedB = 1` over `ZMod 2` (an actual `Matrix` equality, not just a Python audit).
5. `complex_border_surjective`: the integral 0/1 lift of `actualA` has a surjective complex `mulVec`, from the mod-2 right inverse and nonzero complex determinant.

**CI runs:** [whole GF(2) matrix 46172947205](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46172947205), [complex surjectivity 46173387128](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46173387128). Both **success** with explicit accepted axiom reports.

## What still needs formal proof

- Define coordinate-preserving finite equivalences between these packed 280 boundary rows and `Fin 7 × (Fin 2 × Fin 11 ⊕ Fin 9 × Fin 2)`, plus between 303 columns and `(Fin 7 × (Fin 7 ⊕ (Fin 11 ⊕ Fin 11))) ⊕ (Fin 25 × (Fin 2 ⊕ Fin 2))`. These equivalences must be proven to preserve **exact** row/column formulas, not merely dimensions.
- Transport `complex_border_surjective` to the precise `SixSliceTensor.Border 7 9 2 25 7` existential and tangent spanning equations, including the boundary predicate `j.isLeft=true ∨ k.isLeft=true`, based on upstream `reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean`.
- Because `SixSliceTensor.Border` and `grow` are `private` upstream, plan a valid formal reduction/companion proof strategy that can be checked in the official pinned environment without bypassing the one-new-file rule. The independent standalone complex surjectivity theorem is **not** yet a proof of `Border` as defined in the parent module.
- Once the exact Border predicate and 7×9 base `Spans 7 9 9 25` are connected, use the already separately kernel-checked `Cross(7,2,7)` and `SixSliceTensor.grow` to derive `Spans 7 (9+2t) (9+2t) (25+7t)`. This is sharp only for specific widths (e.g. 9, 11, 13), not universally for all odd widths.
- Continue the separate 7×15 base + 7×15→17 border and 7×85 transition, even seven-slice squares, five-/six-slice squares, and strictly rectangular formats. These are **still open** in the general conjecture.

The correct next result is a **Lean proof of the actual Border existential**, not another GF(2) arithmetic re-audit. Maintain exact statement and standard axiom restrictions; never silently assume the private predicate or claim the general conjecture settled.
