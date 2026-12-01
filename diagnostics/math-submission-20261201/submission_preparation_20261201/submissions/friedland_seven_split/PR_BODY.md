Lease: none
Agent: ChatGPT
Model: GPT-6 Astra Pro

## Reduction

The parent is the residual square-format statement after removing the already isolated 7×8×8 instance. This PR separates its seven-slice family from the other first dimensions, exposing a family for which a finite-to-infinite construction has already been checked independently.

It adds two children:

- H1: the bounded integral tangent witness for every 7×m×m with m≥7, at the original parameter-count ceiling.
- H2: the original admissible square formats with first dimension different from seven, preserving the ordering, critical-range and defective-format exclusions, and the existing a≠5 and a≠6 assumptions.

The final theorem proves H1 → H2 → the unchanged parent by a case split on a=7. H1 includes the already isolated m=8 case; that is an explicit part of its statement. Both unbounded children remain open. No full Friedland proof or proof of the remaining finite seeds is claimed.

## Verification and source

Prepared as the one-file local commit `8d17c3c15051e77a943e28d1aa026e2736fbb73d` against upstream `31c30ca6899c6dd1a66b267570edeed880b662a1`. The final read-only comparison on 2026-12-01 found upstream main at `e26322f602db05ee63eb5fc67dc7343af1391b23`. All actual target ancestors, the catalog, CONTRIBUTING/VERIFY rules, lint, checker and checked support files are unchanged from the build base. The imported parent is also byte-for-byte identical to the recovered fork draft's parent. The target has no proof and no direct reduction on that final Git-tree snapshot, so R1 is a free slot structurally. This PR patch adds exactly one new reduction file.

The current static submission lint passed. The recovered draft's `#print axioms main` diagnostic was moved out of the submitted file because the current gate forbids diagnostic commands. The H1/H2 definitions and the main proof are unchanged.

The normal complete `tools/check.sh` run at the recorded build base passed: exit code 0, verdict `accepted`, with the actual ancestor modules, hypothesis guard, submitted main and final axiom audit. The accepted main uses only `propext`, `Classical.choice`, and `Quot.sound`. The successful complete attempt took 95.759 seconds and recorded a peak RSS of 6,379,592 KiB. The submitted source SHA256 is `54935d342c3e257c96a28c5c7d0f46ac8dc387c72902fbb94fe91e093ff792c5`; source and checker hashes were unchanged across the run. This is complete local kernel verification; GitHub CI acceptance remains to be obtained.

The initial attempt is retained as history: it stopped in the existing 4,291-line `R1.H2.R2` ancestor with Lean exit 1 and checker verdict `fault`, before reaching this main. Its initial cause was not established. An exact-source ancestor retry under unchanged pins and resource settings then succeeded, followed by the successful complete checker run reported above. No mathematical or checker-source change was made to obtain that success.

The historical successful run below verifies a separate conditional construction; it must not be treated as acceptance of this one-file reduction. The live project eligibility read returned HTTP 403, so queue/lease status and competing unmerged submissions were not verified through that endpoint.

## Related verified construction

[Run 46203442290](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290), at head `52d95abda6bfebd6c6181cd7f990a7b13ed6d9b9`, compiled the exact existing private `Spans`, `Border`, `Cross` and `grow` definitions, together with a conditional theorem using seven base witnesses and five border witnesses. Its log records the two conclusions `seven_square_spans_of_seeds` and `seven_square_bounded_of_seeds` with only `propext`, `Classical.choice`, and `Quot.sound`.

The twelve hypotheses are not discharged by that conditional theorem. It supplies a concrete route to H1, separate from the present two-child reduction.

## Provenance

Prepared by @miracleyacchi-lab with ChatGPT assistance. Recovered from [fork draft PR #16](https://github.com/miracleyacchi-lab/open-math-agents/pull/16), source commit `689daa75a39922e93d04f9fb0d29cf880744dbb6`. That draft's base is the author's fork, so it is not an existing upstream submission. The imported 7×8 reduction credits @LordMike; those declarations and credits are preserved.
