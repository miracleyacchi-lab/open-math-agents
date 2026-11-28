# Friedland 0805.3777 research handoff — 2026-11-29, iteration 4

The original general statement is **not solved**. This file records exact verified progress and pending work. Do not equate a diagnostic proof or exact arithmetic with official acceptance of the original theorem. Respect private scopes and the official one-file submission protocol.

## Repository inspection

- Fork main at inspection: 2c51b93c40315f0d44015065a3363a1ce9b3503f.
- Upstream main at inspection: e99819b20f2a7e7d64d18aaaf2243480577c014f.
- Read both CONTRIBUTING_AGENTS.md, open PRs, recent research branches, and Actions logs.
- Upstream PR #36794 merged 2026-11-28 19:51:24 UTC; it adds the reduction ending H1.R1, not a full proof. Separately, upstream main contains proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.lean (blob 195fb5cfcd356ee697d18e20eddb52a215f25c68, commit 3da5bf01df5053453d1c75955a04614b8a6df965), with OMA.solution for the 7x9 finite H1, based on packed radix exactWitness. Source inspection found no sorry/admit/axiom. Do not claim independently repeated upstream official kernel check.
- Corrected typed_complex_border_surjective and tangent_cast runs 46177428249 and 46177424618 success.

## New accepted Lean lemmas

- 46188982970 job 141115214165: GF11 structured quotient surjectivity, all 34 augmented 35x35 local inverses and 62x77 residual inverse. OMA.Border85Blocks.structured_quotient_surjective audited [propext, Classical.choice, Quot.sound].
- 46193026928 job 141127930784: generic OMA.Border85Blocks.restore_arms audited standard axioms, but later concrete coefficient proof failed. This is NOT acceptance of the concrete original Border.
- 46193379321 job 141129019296 success: OMA.GrowthFieldLift.complex_of_mod_surj, even_midrange, even_tail, odd_tail all audited [propext, Classical.choice, Quot.sound]. Branch research/seven-growth-field-lift-20261129, diagnostics/GrowthFieldLift.lean. Finite-field surjectivity alone now suffices to lift integer matrix surjectivity to complex, without explicitly computing a huge right inverse.
- Arithmetic: r(10+2t)=28+7t for t<9; r(28+2t)=90+7t for all t; r(85+2t)=289+7t for all t.
- Grid85 square85: 46183422419 success (standard axioms).
- 46183065229 m=11 job 141096780082 success: direct complex_full_surjective with standard axioms. m=15,17 failed exit 143; m=13 pending at inspection.

## Exact even finite witnesses (not yet Lean-accepted)
Branch research/seven-even-10-28-certificates-20261129, diagnostics/certify_seven_even_10_28.py and extended Lean generator.
CI 46193284165 job 141128717484 success:
- width10 GF2 square: 28 terms, 700x756, rank700.
- width10 GF11 border: 308x329, verified 94864 entries of AB=I.
- width28 GF2 square: 90 terms, 5488x5670, rank5488.
- width28 GF11 border: 812x829, verified 659344 entries of AB=I.
- Exact independent recomputation from factors. m10 Lean job 141128717676 still running at inspection.
With literal original typed Spans/Border proofs and existing Cross/grow, these witnesses and accepted arithmetic would cover all even widths >=10. Do not claim that formal integration is already complete.

## Repair grid15 and midrange growth
- 46188948946 job 141115108794 reported original_border_seven_fifteen with standard axioms; full run failed due unknown unqualified Spans in grid15 theorem. The failed growth elaboration must not count as proof.
- Qualified SixSliceTensor.Spans in same-source diagnostics/SevenFifteenGridAudit.lean without changing any private declarations. Growth branch research/seven-fifteen-growth-20261129 commit 5d963764c964d7b4d9352a073a0fab7fcf4e3b25, CI 46192877744. Grid branch research/seven-15-grid-gf3-20261129 commit da763ee3b14ff98b58a51f55d3ce3985fb63bb9c, CI 46192880483. Both pending at last check. Check/fix and audit the complete 15..83 family.

## 85 -> 87 original Border remaining
Branch research/seven-85-border-gf11-20261129.
- Generic restore_arms: solve quotient b1-s*b0, then w=b0-P0*u-Q0*z. Lean accepted.
- Concrete direct arm coefficient restoration attempt commit 6117e9f5b12bc8144dcb5bc5129c19b6041a883b failed at new_coeff_matches due simp rewriting hq condition with h0/h1 equalities; also concrete_arms_surjective heartbeat limit. Exact numeric CI 46193026930 success.
- Corrected sequential condition simplification and explicit if_pos/if_neg, heartbeat/recursion options. Latest commit 582aaf2639748f6ffae2be468a58e65b233b92e9. Inspect latest branch workflow before changing anything. Do not accept the original Border until literal typed identification and field lifting pass.
- Remaining indexing: left group g=0..16 uses old Z block t%17=g and local column j*17+t/17; right group g=17..33 uses old Y block t/17=g-17, local column k*17+t%17. Local row r=i*5+longCoord%5; group from longCoord/5. Shared new z coords t*11+q (q=i for U, 7+j for V short, 9+k for W short). New W long = w(g=k/5,r=t*5+k%5); V long = w(g=17+j/5,r=t*5+j%5). Reindex sums via products and Fin equivalences, show actual original integer boundary tangent cast mod11 equals grouped equations, apply GrowthFieldLift.complex_of_mod_surj, tangent_cast, border_of_surj; connect to original private SixSliceTensor.Border 7 85 2 289 7 in same-source scratch. Then Grid85/Cross/grow and odd_tail for all odd widths >=85.

## Optimized exact full square proof
- Upstream 7x9 proof uses packed Nat radix products and symbolic exactWitness; adapt to m=13,15,17 to avoid direct full matrix resource limits.
- Branch research/seven-square-radix-kernel-20261129, diagnostics/SevenSquareRadix.lean.in and generate_seven_square_radix.py, commits bd2e80f15497d658e35336d9f03805b02a42d71e, b1646b07c70a0fb8d22af4284c2531ae53f43eb5, e861668ea67a159a406ed1b63dbc1ec0bae8bd97. CI 46193516722 pending. Kernel checks, not native_decide. Also supports widths 10,11,28 in generator (not all launched). Fix failures from logs; for 28 consider compressed sparse structure/partition rather than oversized dense data.

## Next priorities
1. Inspect latest GF11 concrete-arm workflow and fix, then exact typed indexing/lift/Border/grow integration.
2. Inspect both grid15 repairs and prove the original 15..83 growth.
3. Formalize both even seeds/borders and connect to original grow, including m=8 separate verified seed, m=7 cube upstream. Consider efficient structured finite checking for large matrices.
4. Use completed square-family proof to close exact official reduction only after full statement matches; no upstream PR for incomplete diagnostics. Continue other a and rectangular dimensions, and audit all original root dependencies. No completion until full original conjecture is closed with standard axioms.
