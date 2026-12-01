# Friedland 7-slice odd square research handoff — 2026-11-29 JST

## Pinned repositories and rules

- Fork main at start: 2c51b93c40315f0d44015065a3363a1ce9b3503f.
- Upstream main at start: f376547df7adf839dd2266582a87f323cdce544e.
- Upstream PR [#36794](https://github.com/lefttosolve2/open-math-agents/pull/36794) remains open/unmerged. The agent protocol requires one new proof file per official proof PR. No private declaration name or upstream parent file has been changed or exposed.
- The research branches below are diagnostics, not accepted official proof submissions.

## Verified Lean repairs

- [Run 46177424618](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177424618) accepted `OMA.BorderLinearBridge.tangent_cast` with [propext, Classical.choice, Quot.sound]. The failed proof did not fully split the Sum constructors; this version splits boundary rows and variation columns before resolving conditional casts.
- [Run 46177428249](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177428249) accepted `OMA.SevenNineBorderKernel.typed_complex_border_surjective` with the same three standard axioms. The two independently written packed coordinate maps and entry definitions were proved definitionally equal (rfl).
- Integrated sum-axis exact Border proof, branch `research/seven-nine-border-exact-link-20261129`, commit 6354697f90b4b26e787dbb1115365437ce510b4e, [run 46177504944](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177504944) was still running at this handoff. It checks every entry from the six pinned factor arrays against the actual Sum-indexed tangent formula, uses the accepted cast and surjectivity proofs, and proves the copied literal Border proposition. Do not treat it as accepted before checking CI. Even successful CI does not yet link to the original privately scoped `SixSliceTensor.Border` and `grow`.

## New exact finite certificates

The explicit binary witnesses in `diagnostics/certify_seven_odd_13_15_17_gf2.py` were checked locally and by [run 46177682729](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177682729).

| Format or boundary | Rank-one terms | Matrix size | GF(2) rank |
|---|---:|---:|---:|
| 7×13×13 | 39 | 1183×1287 | 1183 |
| 7×15×15 | 45 | 1575×1665 | 1575 |
| 7×17×17 | 52 | 2023×2132 | 2023 |
| Border(7,15,2,45,7) | 45 old + 7 new | 448×467 | 448 |

The 7×11×11 direct certificate was checked previously by [run 46170730077](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46170730077). These Python results are reproducible exact finite calculations, not kernel acceptance of the finite theorem.

The 7×15→7×17 factors are explicitly compatible: pad the old 15-axis factors by two initial zeros and append the seven new factors. A separate JS column elimination computed and independently checked all 448 inverse columns. The generated Lean file `diagnostics/SevenFifteenBorderKernel.lean` (branch `research/seven-fifteen-border-kernel-20261129`, commit 858818b70a2588f3f70d8c00b35ac9e4a186fe3f) checks all 209,216 matrix entries, all 448 inverse columns, the matrix identity, and transfer of surjectivity to complex numbers. [Run 46177755120](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177755120) was still running. No Lean acceptance yet. The next tasks are checking and fixing that job, then linking the exact Sum-indexed Border formula (as for 7×9).

## Arithmetic and the next mathematical obstruction

Let m=15+2t and r=45+7t. Direct expansion gives
`r*(2*m+5)-7*m*m = 5*t`,
`(r-1)*(2*m+5)-7*m*m = t-35`,
`(r-2)*(2*m+5)-7*m*m = -70-3*t`.

Therefore the target critical ceiling is 45+7t for 0≤t<35, and 44+7t for t≥35. Thus, conditional on a formal 7×15 base, the new 15→17 border and Cross(7,2,7), the upstream growth construction gives optimal rank for all odd m from 15 through 83. It gives one too many terms starting at m=85.

At m=83 the target is 283 and at m=85 it is exactly 289. The naive 83→85 Border(7,83,2,283,6) cannot be surjective even before accounting for scaling redundancies: there are only 6*(7+2*85)+4*283=2194 columns versus 7*(85²-83²)=2352 rows. Likewise the naive 13→15 Border with 39 old and 6 new has 378 columns versus 392 rows. This is why we found a new direct 15 witness rather than forcing that growth step.

More generally, for target perfect format r_total*(a+2*m-2)=a*m², a block construction from d<m with a strictly slack base cannot have enough effective boundary directions:
`extra*(a+2*m-2)+2*base*(m-d) = r_total*(a+2*m-2)-base*(a+2*d-2) < a*(m²-d²)`.
The missing step is a different construction, e.g. a direct perfect 85 witness or a larger-width border from the perfect 15 base. This identity is a mathematical diagnostic, not yet a new Lean theorem.

## Next obligations

1. Finish the exact 7×9 Border integration CI, then verify the actual private parent predicate and growth connection without opening private declarations or changing official targets. Use the existing permitted reduction protocol; any same-source diagnostic is not an official proof PR.
2. Complete the formal 7×15→17 certificate, and then exact Sum-indexed link.
3. Formalize the full 7×15 (perfect) tangent witness and full 7×11/13/17 certificates using kernel-checked right inverses, preferably reusable bit-packed computation rather than repeated huge enumeration. The exact factors are pinned above.
4. Complete Cross(7,2,7) and the appropriate official growth proof. Check upstream PRs before submitting new one-file proof PRs.
5. Solve the perfect 85 case and subsequent optimal growth; 5/6 slices and arbitrary rectangular formats must also be covered before claiming the full conjecture.

No complete proof is claimed.

## Later same-run verification updates

- Exact Sum-axis integration [run 46177504944](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177504944) failed only at synthesizing the nested universal Decidable instance for the exact integer-entry enumeration. All previous bridge theorems compiled. Commit 501733c8c1c10134fd588686bace06be5a89a9ca enumerates through the already verified Fin-axis row/column types and transfers the equality by the inverse equivalences. [Run 46177995030](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177995030) is running; inspect logs before making any claim.
- Same-source private-scope audit branch `research/seven-nine-original-border-growth-audit-20261129`, commit 2a96569b104624e34f1ada2d5ea469ddc14b9b68, [run 46178043449](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46178043449). The workflow validates the exact upstream parent blob 673c04b5d83642f872bcde896424ac50edd7ae1e and R1 blob 34ef7941b6dc9418c877acd25fef135c4b446715, appends the diagnostic in a scratch copy of the original source, and checks both `SixSliceTensor.original_border_seven_nine` (literal private Border) and conditional `original_grow_seven_nine` (the original grow with only the base and cross assumptions). This is a same-module diagnostic, not an official proof PR, and does not alter the upstream reduction or open its private declarations. No success claimed until CI concludes.
- The new finite 7×13/15/17 and 15→17 border Python checks have completed successfully in CI. The 448-row Lean job 46177755120 remains in progress.

Priority for the next run: check these three pending CI jobs first, fix the exact-entry enumerator if it still fails, then connect the pinned base and cross witnesses using the allowed one-file official protocol. A successful scratch audit alone is not sufficient for an accepted upstream proof.
