# Friedland proof research — 2026-11-29, run 6

**Not solved.** No new axioms, sorry, or weakened target permitted. All experimental integration remains on research branches; do not change upstream private definitions or bypass the official one-file proof protocol.

## Baseline
Fork main inspected at 2c51b93c40315f0d44015065a3363a1ce9b3503f; upstream main at 058c4d49d4cd90264c7a7b4a1b8352e8a1dab95b. Read both CONTRIBUTING_AGENTS.md and original reductions. Upstream PR #36794 merged at 2026-11-28T19:51:24Z. Early failed CI runs 46175024089 and 46175175316 were superseded by successful 46177428249 and 46177424618. Previous detailed state: FRIEDLAND_HANDOFF_20261129_RUN5.md.

## New verified results
- Branch research/seven-square-radix-kernel-20261129, points commit ef12f7d6e13c7cf5d3bfe92e2c1f0089bdc57d67, workflow ab373091567aa58c1ab9b9b32b453bcfe797545a.
- Exact GF2 right inverse and bounded integer tangent witnesses accepted by Lean for (7,7,7), r=19, 343x399; (7,8,8), r=22, 448x506; (7,11,11), r=32, 847x928.
- Run 46203278306, jobs 141160109591, 141160109781, 141160109839 respectively. All three logs explicitly report OMA.TangentRadixSquare.bounded_square depends only on [propext, Classical.choice, Quot.sound].
- Existing odd 9..83 results and 85 seed remain; even 10 seed is accepted. Do not confuse finite witness results with whole square or rectangular families.

## Repairs, jobs still pending at snapshot
- 85 boundary sparse audit 46199704201: unknown identifiers g/r after substitution, missing Fact (Nat.Prime 11). Fixed explicit subst h/j and local prime instance in 15187499259761fdd07a86c89a64a1e1b28a0187. Old full structured attempt 46198606025 timed out after 3000s. Replace expensive general coefficient ring comparisons with finite local kernel checks of identical expressions, e5cca3f0c90cd05eefb483ccee28963c54d83c02; full strict axiom workflow 4ca4e41725f16e20c7d81561701b7a829363208b. Branch research/seven-85-border-grouped-matrix-20261129, run 46203214970. Check final exact Border85Blocks theorem, then connect to literal original private Border and grow.
- Even borders 10->12 and 28->30: run 46198956995 attempt 1 runner shutdown exit 143 after successful exact arithmetic. Rerun initiated, attempt 2. Not kernel-proved until successful log.
- Even radix seed 28: run 46199085711 first attempt failed; job log 404 BlobNotFound, no inferred mathematical failure. Attempt 2 initiated.
- Conditional assembly all seven-slice square widths >=7: research/seven-square-family-closure-20261129, diagnostic SevenSquareFamilyClosure.lean fee3114193bc492c4bf7c48f9b3e40f5d44eaa3a; workflow 52d95abda6bfebd6c6181cd7f990a7b13ed6d9b9, run 46203442290. Uses literal original private grow/Cross and public CriticalReduction.bounded_of_witness. Explicit assumptions on seven seeds and five boundaries. Verify, fix if necessary; discharge assumptions with accepted witnesses, especially 85,10,28 borders and 28 seed. Never claim conditional assembly as unconditional.
- New 8x33x33 grid seed: critical r=121, 11x11 blocks of width 3, one point per cell. Local 72x294 matrix GF3 exact full row rank, right inverse checked in JS. Independent Python verifier and explicit factors, original private Grid.spans_of_cell proof template on research/eight-33-grid-gf3-20261129 (988a1d0dcc4efa352ffdd78f9ad84366fc8ef383, bb695d9d72c95679f2e7c218ad08ae7918f3edbc, e632cdbf7787a8c91edfcc5614249eb2f56f58f4). Workflow 7ea29342bc14a3eecb27613290cb524ea8874bf0, run 46203809329. Pending Lean. Natural next mathematical task is 8-slice seed/border growth with r8(m)=4m-12+ceil(36/(m+3)); 33 is first odd width in final regime, 34 even first. Need 33->35 optimal border, not yet computed.

## Next
Inspect all jobs above and exact logs before stating any proof. Finish literal original Border, grow, and bounded witness for seven-slice family; audit any official target file under upstream protocol before PR. Continue eight and higher square widths, other unresolved square and strict rectangle obligations. General original Friedland conjecture remains unproved.

## Final status check
Run 46198956995 attempt 2 width 28 job 141159671185 failed again due to runner shutdown exit 143, after GF11_PACKED_BORDER_EXACT width=28 rows=812 cols=829 products=659344 and Lean generation. No Lean proof error observed. Width 10 remains running. Consider splitting the certificate into reusable smaller kernel lemmas/jobs to mitigate interruptions. Other new audits still running at final status check.
