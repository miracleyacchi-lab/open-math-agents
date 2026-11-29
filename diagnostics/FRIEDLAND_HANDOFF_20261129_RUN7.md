# Friedland proof research — 2026-11-29, run 7

**Unsolved.** Do not treat numerical certificates or conditional results as a proof of the conjecture. The official one-file/lease protocol and private definitions are unchanged. New files are research-only.

## Baseline verified
- Fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f; upstream main 864c84e5974b8e8a45a436a149bb79dc364e2cf5. Both CONTRIBUTING_AGENTS.md read. Relevant open upstream PRs inspected, including #10548, #18795, #48003 and #46705. #36794 was merged at 2026-11-28T19:51:24Z.
- 46203809329 job 141161748277: log explicitly contains ORIGINAL_GRID33_SPANS_KERNEL_ACCEPTED and SixSliceCertificate.GridEight33.square33 depends on [propext, Classical.choice, Quot.sound]. This is the original Grid-based 8x33x33 r=121 seed.
- 46203442290 job 141160611457: both SixSliceTensor.seven_square_spans_of_seeds and seven_square_bounded_of_seeds accepted, with standard three axioms. CONDITIONAL ONLY. The seven-square family still needs 85,10,28 exact borders, 28 square seed, and verified integration of existing seeds.
- 46203214963 job 141159909296: original grouped/reindex/surjectivity bridge lemmas accepted. Exact sparse coefficient match 46203214970 had been cancelled. Requested rerun of job 141159908525; connector confirmed success of rerun request, run now queued, not Lean acceptance.
- 46198956995 latest jobs 141159671185 (28) and 141159671431 (10) both exit 143 runner shutdown after successful exact arithmetic (812x829 and 308x329); 46199085711 width28 job 141160240715 likewise exit 143 after RADIX_INVERSE_EXACT. Width10 job 141160241986 passed. Do not infer a mathematical failure or kernel acceptance from interrupted jobs.
- Previous early 46175024089 and 46175175316 superseded by accepted 46177428249 and 46177424618; original 7x9 growth and 15..83 already verified as earlier handoffs describe.

## New exact numerical results and general proof work
Branch research/structured-borders-seven-eight-20261129.
- diagnostics/structured_borders_seven_eight.py d4cb0cb572c21ac1d2f46983573939b9fb5cf756.
- Local Python exact GF(11) Gaussian elimination, deterministic numpy 2.3.5 seed 20261129, with old y,z factors supported on the SAME small coordinate block. All four complete boundary matrices had full row rank, independently also reduced to local old-column pivots and a residual matrix (the actual long-arm coefficients are eliminated by subtracting the appropriate short slope times the first short coordinate).
  * (7,10) 308x329 rank 308; width blocks [5,5], old terms [14,14]; residual 56x77 rank 56.
  * (7,28) 812x829 rank 812; seven width-4 blocks, counts [13]*6+[12]; residual 60x77 rank 60.
  * (8,33) 1088x1108 rank 1088; eleven width-3 blocks, eleven old terms each; residual 76x96 rank 76.
  * (8,34) 1120x1140 rank 1120; [3]*10+[4], counts [11]*10+[15]; residual 78x96 rank 78 (two local pivot deficits beyond dimension count, accommodated by shared columns).
  Local row rank tests are not Lean proofs. The committed verifier also checks block support, long-coordinate identity and slope matrices, exact invertible row transforms, residual right inverse, and exports finite factors/transforms/inverse for audit. Check its independent Actions result when available.
- Generic Lean unequal-block assembly and residual map: diagnostics/UnequalBorderBlocks.lean a94dae67f85f93a0b9fa5e92092df10070435ece. Works with dependent block sizes and selected pivot counts; proof candidate, not yet verified. First check Lean errors and axiom audit, then generate small-block proofs and actual coefficient matching. Use the existing restore_arms, tangent_cast and complex_of_mod_surj bridges.
- diagnostics/EightSquareTail.lean 62aece1042ae432d0b3595a1f326ac5b3be33daf: arithmetic r8(33+2t)=121+8t, r8(34+2t)=125+8t, conditional original private grow proof for m>=33; CrossSmall.crossAll reused from verified source. These are candidates pending Lean verification. Exact tails need 33 and 34 seed and borders, not merely rank computation.
- diagnostics/certify_eight34_gf2.py 177f302aa1558ce599b247dd8ad77981f0ecd3b6: local Python exact GF2 bit-row elimination at (8,34,34), 125 factors, 9248x9500 matrix, rank 9248 with random.Random(20261129), elapsed 2.28s in local execution. Separate dense right-inverse generation attempt hit local timeout; no right inverse acceptance claimed. Need efficient chunked or structured formal certificate.
- .github/workflows/verify-structured-borders-seven-eight.yml final 06c43bb628ddd40ce296adac54470828ac4debf6; exact arithmetic plus strict Lean proof job. Workflow committed, but Actions API returned an empty run list at snapshot. Check actual workflow run before claiming any new Lean acceptance or independent CI result.

## 7x28 resource reduction pilot
Branch research/seven-28-radix-chunk-pilot-20261129:
- diagnostics/generate_seven_28_radix_chunk.py 8d84e718428066ceae0cbe3e55963eefce92f0bc, derived from existing 7x28 radix template; only 48 inverse basis words per job, same exact old factors and full row index. New theorem checked_chunk asserts existence of packed witness for each selected row, not bounded_square or an unconditional seed.
- .github/workflows/verify-seven-28-radix-chunk.yml 5783b153da7eb1a490a7f6e10d8406193f4625f0 checks start=0,2720,5440 separately. API returned empty run list at snapshot; inspect future actual jobs. After pilot, plan official reductions with exact common factors and exhaustive row coverage; do not submit scratch multi-file proof as an official one-file proof.

## Next highest priority
Check new workflow and retry status, including 46203214970. Repair Lean code based on actual logs, not guesses. Formalize structured local matrices and residual right inverses, discharge literal private Border and grow hypotheses in seven-square closure, continue 7x28 seed. Then 8-slice tail and remaining 8-slice finite widths, general rectangular families. Upstream #18795 describes fixed-rank endpoint projection for rectangles; inspect its exact hypotheses and avoid duplicate work. No new public PR is justified from today's unverified candidates. Original full Friedland statement remains unproved.
