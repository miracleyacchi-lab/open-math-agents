# Friedland 0805.3777 — checkpoint, 2026-11-29 JST (run 3)

This is a research handoff, not an official proof or a claim of a proof of the complete conjecture. Preserve original proposition, private scope and one-file upstream protocol. No sorry or added axioms.

## Upstream checked
- fork main at initial inspection: 2c51b93c40315f0d44015065a3363a1ce9b3503f
- upstream main at initial inspection: c70c87f3b8f4d5672e283b3c5e4afb6bd34af860
- BOTH CONTRIBUTING_AGENTS.md checked. Upstream PR #36794 is **merged**, 2026-11-28 19:51:24 UTC, merge f6bd3028ccf3371295b4e5515710d4845a605eb1. Do not recreate the finite 7x9 PR. Upstream 5-slice square proof R1.H1 (blob 09b802c0f2ee790bc49564c4518417acb81d176b) and 6-slice square proof R1.H2.R1.H1 (blob 4d2a76861fe12a8d67d34343c05cb666f2cdb155) both present on main. Remaining other squares and strict rectangles not solved by this checkpoint. Inspect current open related PRs before submitting; upstream is actively splitting rectangular goals.

## Accepted Lean kernel checks (logs examined)
- 46183162580 / job 141097093072: original same-source private Border 7 9 2 25 7, Cross 7 2 7, Spans 7 9 9 25 and original grow integrated; unconditional_seven_nine_growth and optimal_nine_eleven_thirteen accepted. Only propext, Classical.choice, Quot.sound. For any t, Spans 7 (9+2*t) (9+2*t) (25+7*t); optimum for t=0,1,2.
- 46182963429 / job 141096458088: OMA.SevenFifteenBorderKernel.exact_border_seven_fifteen, same typed existence statement Border 7 15 2 45 7, accepted with only standard axioms. Literal original private-scope connection not yet confirmed.
- 46183422419 / job 141097892545: SixSliceCertificate.Grid85.square85, literal original Spans 7 85 85 289, accepted with only standard axioms. GF3 local grid witness (g=17,d=5,s=1), 175 rows.
- 46183065229: direct full tangent m=11 accepted (job 141096780082); m=15 and 17 failed exit 143, m=13 still running at last inspection. Do not count failed jobs as kernel proofs.

## Breakthrough: GF(11) boundary 85 -> 87
Branch research/seven-85-border-gf11-20261129.
- diagnostics/certify_seven_85_border_gf11.py; exact integer elimination (not floating point) on original 2408 x 2423 matrix. CI 46188264368 job 141112970962 printed QUOTIENT_RANKS (578, 578, 62, 2408), DIRECT_ORIGINAL_MATRIX (2408,2423) 2408 and BORDER_85_GF11_FULL_ROW_RANK_VERIFIED. Explicit factors generated from NumPy 2.3.5 PCG64 seed 20261129. New x=e_i, short axes (1,s_i),(1,t_i), distinct slopes in GF11.
- Avoid prior misleading xorshift low-bit stream in GF2 random factor generation: its linear 32-bit state imposes strong long-vector correlations.
- More efficient structured variant diagnostics/certify_seven_85_border_structured_gf11.py: 289 old factors supported in 17x17 grid of width 5; 34 local 35x34 quotient blocks, 62x77 residual; direct full rank checked independently. CI 46188771169 log printed STRUCTURED_GF11_FULL_RANK 1156 62 1190 2408 and STRUCTURED_GF11_LOCAL_RIGHT_INVERSES_VERIFIED 34. Exact arithmetic verified; Lean block assembly had two errors (sum simp normal form and rw of local let).
- Fixed both in diagnostics/Border85BlockAssembly.lean, commit f0371e0ede8eb926a1086da9b5551ec9df1edc30: use explicit change and simp only; explicit let unfolding by change. Recheck CI 46188982970. It generates packed concrete data and verifies local augmented inverses and residual inverse via decide +kernel in diagnostics/Border85StructuredTemplate.lean. This is NOT yet the original full tangent surjectivity theorem. Once passes, formally restore each arm's eliminated coordinate (subtract slope_i times row 0, then solve row 0 with the long-axis variation of new point i), show actual original matrix identities in GF11, combine center, lift integer matrix surjectivity to complex via a nonzero determinant/right inverse, and invoke original typed border bridge. Must actually prove literal Border 7 85 2 289 7 and link to original grow.
- Arithmetic: for m=85+2t, (175+4t)*(289+7t) - 7*(85+2t)^2 = t. Thus ceiling is 289+7t for every natural t (prove with original ceiling_between). With above border + Grid85 + Cross, covers ALL odd widths >=85, not merely 87. Not claimed yet as kernel proof.

## Midrange grid15 and growth
- New GF3 grid proof at research/seven-15-grid-gf3-20261129, commit a0fd2f59eaac5abb78fe377c2ae68b55b9877143. g=3,d=5,s=5: 45 global terms; 175x425 local matrix right inverse exactly verified. diagnostics/SevenFifteenGridAudit.lean, independent Python verifier; CI 46188499629 pending.
- New research/seven-fifteen-growth-20261129, commit 39ee5caf05a227613f3360f1164e949a0de63239, CI 46188948946. Combines grid15, exact 15-border, Cross and original private grow in same pinned source scratch only. Theorem optimal_seven_fifteen_to_eighty_three, t<35. Need inspect CI and fix any issues. At m=15+2t, ceiling 45+7t if t<35 (difference 5t; previous-rank bound fails at t=35), and 44+7t if t>=35. No assumptions in intended final theorem.

## Priority for next continuation
1. Inspect/fix 46188982970, 46188499629, 46188948946, 46183065229; distinguish finite arithmetic vs Lean kernel proof. 
2. Finish literal Border 7 85 2 289 7 + grow + ceiling arithmetic; complete odd 7-slice family. Do not confuse the impossible 83->85 SIX extra variant with the successful new 85 base and 85->87 SEVEN extra.
3. Even 7-slice widths (8,10,28 base thresholds) and general higher square/rectangular goals; inspect upstream latest.
4. Use only actual official complete targets and the official one-file protocol for any PR; scratch diagnostics intentionally separate. No full conjecture resolution.
