# Friedland research handoff — 2026-11-29 run 8

Root conjecture remains unsolved. This is research-only; no official submission or weakening of the original theorem.

## Checked
- Fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f; upstream main 05f36618347ef16ce18a785c90025632ddd12f63. Both CONTRIBUTING_AGENTS.md read, original R1.H2.R2 private Spans/Border/Cross/Growth/Grid source inspected. Upstream PR #36794 merged 2026-11-28T19:51:24Z. Related open PRs #10548 and #18795 inspected; endpoint projection still proposed, not a closed root theorem.
- Original CI 46175024089, 46175175316 failed, superseded by successful 46177428249, 46177424618. 46203809329 and 46203442290 remain success. 46198956995 and width28 job in 46199085711 remain failure. 46203214970 queued after rerun; no new acceptance. Latest Actions list has no new runs for structured-borders-seven-eight, seven-28-radix-chunk-pilot, or this branch at the observation point. Do not claim CI executed successfully.
- Previous handoff: research/friedland-handoff-20261129-run7, diagnostics/FRIEDLAND_HANDOFF_20261129_RUN7.md.

## New exact mathematical certificate for 7x28x28
Split only the middle axis 28=14+14, each group contains 45 terms, all 90 terms have unrestricted first/third factors. For each local group, the row count is 7*14*28=2744. Column count is 90*14+45*(7+28)=2835, with effective dimension at most 2745 after removing the 2 redundant tangent directions per own term. This is not the naive equal square grid, which would have insufficient capacity in some cells.
- diagnostics/seven28_half_gf3.py (71925e5dc7831ac71140466ba67c014416f30f2a): exact bitplane GF(3) Gaussian elimination. Local run achieved 2744/2744 at seed 20261140. Initial GF(2) ten seeds failed (best 2717); GF(3) first eleven seeds failed (best 2743).
- diagnostics/seven28_half_inverse.py (a9fe20b5a3083917a4017805039aed9fa5e57ee5): reconstructs B with 2835x2744 entries, independently checks all 2744^2=7529536 entries of A B = I mod 3. Local actual output GF3_HALF_RIGHT_INVERSE_EXACT 2744 2835 7529536. The generated inverse is ~3.7MB JSON. Reproducible generator saved, not a claim that Lean accepted it.
- IMPORTANT: the same concrete first/third factors need NOT work in both local groups. Holding the first group's factors fixed and trying other second-group factors did not yield full rank in tested seeds. Relabel the successful local witness to the other group, then use simultaneous nonvanishing of determinant polynomials over C to get shared factors; distinct local witnesses must not be conflated.
- diagnostics/Seven28OneAxis.lean (6c1d5133c963f4b540336649e4ed6c82ea1e32bd): candidate generic gluing theorem SixSliceTensor.OneAxis.spans_of_local, with hypothesis independent local surjectivity at each group, conclusion literal SixSliceTensor.Spans a (q*d) c (q*n). Uses original Growth.simultaneous_surjectivity. This file is appended to the unchanged pinned parent only for research audit, not an official multi-file PR. Lean not yet checked.
- .github/workflows/verify-seven28-one-axis-split.yml (3c43a0943617620929c3a7b6fae8576e69515cdd): independent exact check and Lean gluing audit; API branch runs empty when last checked. No claim of kernel acceptance.

## Next steps
1. Check workflow actual runs and logs, repair generic gluing as necessary. Also check earlier queued grouped border and structured-borders CI; do not retrigger queued runs repeatedly.
2. Formalize packed GF(3) local inverse/product, actual typed matrix coefficient match and field lift using accepted complex_of_mod_surj. For group 1 relabel the two groups (including column point indices); then instantiate spans_of_local at q=2,d=14,n=45,a=7,c=28. This is a smaller alternative to the original 5488x5670 seed certificate, not yet a Lean proof. Prefer block/chunk verification if packed product is too large.
3. Discharge literal 7x28 seed and the three remaining borders 10,28,85, plus existing seed integration; finish unconditional seven-square family. Then eight-square finite widths/tail, general rectangles. Preserve the official one-file rule and exact private definitions. No new PR is justified before kernel audit and valid lease.
