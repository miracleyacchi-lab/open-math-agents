# Friedland research checkpoint — 2026-11-29 JST
This is a research record, not an official one-file solution PR and not a complete proof.
Fork main at start: 2c51b93c40315f0d44015065a3363a1ce9b3503f.
Upstream main at start: 1078d016fdf4811c960b82db9ceda739072e9d9f.
Read both CONTRIBUTING_AGENTS.md; official submissions must satisfy the one-file target protocol. Upstream PR #36794 remains open/unmerged.

## Accepted in Lean (logs inspected)
- 46177428249: repaired typed complex border surjectivity.
- 46177424618: repaired integer-to-complex tangent_cast.
- 46177995030: exact_border_seven_nine, including typed and Sum axes.
- 46178043449: appended scratch audit of exact original pinned parent blob 673c04b5d83642f872bcde896424ac50edd7ae1e; actual private Border 7 9 2 25 7, then original grow with only base and Cross assumptions. Standard axioms.
- 46177755120: 448x467 border from 15 to 17, full GF(2) right inverse and complex surjectivity, standard axioms. Literal original Border 7 15 2 45 7 not yet confirmed.
- 46154267230: prior Cross general lemma. 
No official parent source changed by scratch audits.

## New work, Actions launched (inspect actual logs before claiming acceptance)
- 46182963429 / c365d742d5888441062301342f5825aef7be0084: SevenFifteenExactBorder.lean, exact Sum-indexed Border proof.
- 46183065229 / 705c9646383bca72683d7f3cfd7aedd6131acc50: direct full 7x11/13/15/17 certificates with generated Lean checking.
- 46183162580 / 6cbc763f20c86bb807f484993bbfcba2d6ccb1a0: original private grow, 9 base + Cross + exact Border, unconditional 25+7t and optimal dimensions 9,11,13, subject to CI.
- 46183422419 / 90c06d2faa57da26df09b3d597229c138d21667a: NEW exact grid witness for 7x85x85. Use original Grid.spans_of_cell with g=17,d=5,s=1,a=7. 85=17*5, r=17^2=289; 7*85^2=289*(7+2*85-2). Local cell rows 7*5^2=175, active columns 2*17*5+7=177. GF(2) trials failed; deterministic GF(3) trial 5 (xorshift seed 20261129) gives rank 175. Exact full 175x561 tangent matrix times explicit packed inverse checked entry-by-entry in JavaScript. Independent Python verifier and Lean scratch audit are in branch research/seven-85-grid-gf3-20261129. Omitted pivot columns 89,176 (zero-based active indexing). Lean proof uses original parent private checked, covers_of_rank, Grid.spans_of_cell in the original scratch scope; no new axioms and no official parent changes. Do NOT claim square85 formally accepted before log validation.
- Random GF(2) boundary search 85->87, 2408 rows / 2423 columns: 4 naive trials ranks 1491,1595,1665,1443; 8 trials with new x coordinate basis and nonzero 2-bit y,z directions ranks 1666,1660,1663,1666,1664,1665,1658,1661. No certificate; these trials are not a nonexistence result. Investigate the structure of old/new directions, exact prime-field alternatives, and other extensions.

## Next proof obligations
1. Check/fix the four new runs, then actual original Border 7 15 2 45 7 and unconditional original growth; verify exact arithmetic for odd m=15..83.
2. Check the 85 grid audit. If valid, seek Border 7 85 2 289 7 and corresponding Cross, to extend all odd dimensions >=85 at optimal increments. Need explicit witnesses, not only dimension count. If that border fails, consider rectangular intermediate formats and other grid/block constructions.
3. Verify whether the existing six-slice and five-slice reductions are fully accepted upstream; inspect remaining exact statement/reductions and rectangular families. No claim of full solution from these local results.
4. An official PR must be a valid single-file proof for an actual target. Do not submit scratch append-only audits as official proof PRs, change the original private declarations, or introduce unproved hypotheses.
