# Exact seven-slice square-family split: proof worklog (2026-11-29 JST)

## Scope

The published upstream target `OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1.H2` is the residual strict-interior square-format problem after the finite `(7,8)` split. This branch proposes a new exact two-hypothesis reduction:

* `H1`: all bounded integer tangent witnesses for seven-slice square formats `7×m×m`, `m≥7`, using the **same** critical ceiling and finite-grid bound as the registered parent;
* `H2`: all original square formats except first-axis dimension `a=7`, with the original `a=5,6` and 3-odd exceptions retained.

`reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean` proves `H1 → H2 →` the upstream target by an exact case split on `a=7`. The child statements are not claimed proved.

A clean one-file upstream submission candidate (no scratch helpers or CI files) is in branch `oma/Arxiv0805-seven-square-split-20261129`, commit `feaa61ca048a378873ec49434f1d5c127282d9e1`. **Do not submit until independent Lean checking of the exact source completes.**

## Existing verified theorem linked to the new child

`diagnostics/SevenSquareFamilyClosure.lean` was independently accepted in [run 46203442290](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290) against the exact upstream private `SixSliceTensor.Spans/Border/grow` declarations. It proves a sharp bounded witness for every `7×m×m, m≥7` **conditional on** the twelve finite seeds:
`s7,s8,s9,b9,s15,b15,s85,b85,s10,b10,s28,b28`.

`diagnostics/SevenSquareSeedLink.lean` explicitly connects this exact bounded output to the new `H1` and the parent `H2`. `diagnostics/BoundedToPrivateSpans.lean` additionally proves the general finite-grid-to-complex-Spans implication, without importing a different predicate. Both are **new, currently pending Lean kernel compilation**; do not label them accepted from the prior closure CI.

The source-composition workflow `.github/workflows/verify-friedland-seven-square-separate.yml` pins upstream commit `471db302d7301ebc7c2b966c592e0cc33ed83a41` and Git blob hashes for R1 / R1.H2.R2 / R1.H2.R2.H1.R1, compiles the exact parent declarations, then checks the new reduction and seed link together. At initial check, GitHub Actions had not yet created a run for the new branch. This is a verification availability limitation, not a proof verdict.

## Parallel finite evidence / open obligations

* The merged 7×9 parent reduction is [upstream PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794). The five leaves and nested reduction were individually kernel-accepted in the fork. The upstream PRs for the dependent leaves/nested reduction still require authorized creation. The connector returned 403 to create an upstream PR. A guarded dry-run-by-default helper is `diagnostics/submit_seven_nine_upstream.sh`; it checks the official CI runs before submission and does not merge PRs.
* The direct seven-square radix runs [46203278306](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203278306) check finite formats 7, 8, 11. They do not prove all the infinite seed obligations.
* The seven-85 grouped-system structural theorem was accepted in [46203214963](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214963), but the complete literal factor-to-grouped-matrix match is a distinct CI run [46203214970](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214970) which was **queued** when checked. Neither is proof of all seven-square formats alone.
* The seven-even base and border certificates, other seven-odd base/border seeds, higher first-axis square formats, and strict rectangles remain to be discharged with proofs that preserve the exact parent statements.
* The general Friedland conjecture (arXiv:0805.3777, Conjecture 5.1) is not solved by any of the above partial results.

## Next validation

Run pinned-Lean compilation for the new reduction and seed link; fix concrete errors without changing the target or adding axioms. Only after `#print axioms` reports no `sorryAx` should the one-file reduction branch be submitted for official review. Continue proof of the finite seed obligations (especially literal 7×85 boundary identification and the even family), followed by higher dimensions and rectangles.
