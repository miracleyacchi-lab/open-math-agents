# Additional recovered Friedland grid lemmas

These two standalone modules were recovered from commit
`eddfbcb385cb933c327bd0d465e779ccb841c275`. Their five public theorem statements
now have a fresh strict kernel check and individual axiom audit under Lean 4.33.1
and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The earlier five-module `lean_other` package is unchanged. The two elementary
5,8 coin lemmas are separately verified in `../lean_portfolio`; they are not
duplicated here. Recovered originals remain unchanged.

## 1. Explicit cross-coordinate action

`OMA.UniformOddGrid.cross_coordinate_action`, in
[UniformOddCrossCoordinate.lean](UniformOddCrossCoordinate.lean), concerns an
arbitrary type `H` with decidable equality. Put `Long H = H ⊕ (H ⊕ Unit)` and
`PairArm i = {z : Bool × (H ⊕ Unit) // z ≠ (false, Sum.inl i)}`.
For arbitrary complex targets `TA`, `TB`, and `TS`, the theorem constructs
the central vector and six arm-coordinate families which realize all three
target arrays by the module's explicit `leftArm`, `rightArm`, `singleArm`, and
`central` formulas.

No finite-dimensional counting or genericity premise is needed for this
coordinate statement. Its finite-index reindexing into the original ArmSpan
polynomial matrix and its integration with the other sectors are not supplied
by this theorem. It therefore does not assert the full Friedland conclusion.

The statement and proof are unchanged; only the umbrella import was narrowed
to `Mathlib.Data.Complex.Basic`, and strict implicit-variable settings were added.

## 2. First-axis arithmetic

In namespace `OMA.GridParameters`,
[UniversalGridFirstAxisArithmetic.lean](UniversalGridFirstAxisArithmetic.lean)
proves:

| Theorem | Exact arithmetic content |
|---|---|
| `odd_balance` | For `k : ℕ`, `a=5+2k`, `d=3+2k`, `g=2(k+2)²−1` satisfy `a+2dg=ad²+2`. |
| `even_balance` | For `k : ℕ`, `a=6+2k`, `d=2+k`, `g=d²+d−1` satisfy the same equation. |
| `balanced_grid_ceiling` | For positive `a,d,g` with that balance, `a(dg)² ⌈/⌉ (a+dg+dg−2)=g²`. |
| `candidate_for_every_first_axis` | Every natural `a≥5` admits `d≥2` and `g>0` with `a+2dg=ad²+2`. |

These are dimension-count identities and parameter existence. They do not prove
surjectivity of a local tangent map, a full-rank geometric certificate, or a
universal grid gluing theorem. The ceiling identity overlaps the independently
completed arithmetic lemma in `lean_other/GridFamilyArithmetic.lean`; it is
retained here under its original namespace and original stronger positivity
hypotheses as part of the recovered module.

Two proof repairs were necessary, with every public statement unchanged:
the private ceiling proof now uses strict monotonicity of multiplication rather
than an unsuccessful nonlinear-arithmetic call, and the odd candidate's
positivity proof explicitly supplies `2 ≤ 2*(k+2)*(k+2)`. The initial failed
attempt is recorded separately and is not an accepted build.

## Verification and reproduction

- Accepted record: [verification.json](verification/20261201T022436Z/verification.json)
- [Cross-coordinate compile log](verification/20261201T022436Z/UniformOddCrossCoordinate.log)
- [First-axis arithmetic compile log](verification/20261201T022436Z/UniversalGridFirstAxisArithmetic.log)
- [Five-theorem axiom audit](verification/20261201T022436Z/AxiomAudit.log)
- [Hashes, source commit, and exact change list](SOURCE_MAP.json)

All three accepted invocations returned exit 0 and used `-j1`,
`-DautoImplicit=false`, `-DrelaxedAutoImplicit=false`, and `-DwarningAsError=true`.
The five audit entries contain only standard Lean/Mathlib axioms. This is local
validation; official CI acceptance is not claimed.

```sh
python verify.py
```

The script accepts `--mathlib PATH` and `--lean-bin PATH`, checks the exact
version and pin, and creates a new build directory for every run.
