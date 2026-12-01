# Friedland grid-arm direct sum and new d=7,11 families — 2026-11-29

## Fresh audit
- Fork main: 2c51b93c40315f0d44015065a3363a1ce9b3503f.
- Upstream main: bb26e7993bc0ee4dc99836c2f4ef9913ae8fe553.
- Both CONTRIBUTING_AGENTS.md: one new proofs/<id>.lean per official PR, official checker; this research branch is not a submission.
- Upstream PR #36794 merged 2026-11-28 19:51:24 UTC; fork PR #16 open, not verified.
- Upstream original R1.H2.R2 reduction and R1 parent SHA-1 blobs match both fork and upstream: 673c04b5d83642f872bcde896424ac50edd7ae1e and 34ef7941b6dc9418c877acd25fef135c4b446715.
- Original strict square H1 and strict rectangle H2 still separate obligations; no claim of full solution.
- Latest fork Actions still end at 46203809329 (success). 46203214970 queued. New branch workflow run list returns zero runs as of this audit; commit a1a0cf5b669b7d4464f0f5a44f9429675a17de50 status pending with zero status contexts.

## Exact new local certificates
`node diagnostics/certify_grid_d7_d11.mjs --emit-dir /tmp/grid-arm-cert` reconstructs deterministic GF(3) factors, bit-plane elimination, and exact right inverses. It independently checks the real tangent coefficient map with zero-factor auxiliary points; these are NOT counted as global rank-one points. The checker code's underlying arithmetic was run twice with the two row orders (the second matching the upstream squareCode). Results:

| d | a | g (arm groups) | shape | seed | rank | AB=I entries |
|---|---|---|---|---|---|---|
| 7 | 9 | 31 | 441×443 | 1 | 441 | 194481 |
| 7 | 7 | 24 | 343×343 | 1 | 343 | 117649 |
| 11 | 13 | 71 | 1573×1575 | 8 | 1573 | 2474329 |
| 11 | 11 | 60 | 1331×1331 | 1 | 1331 | 1771561 |

For the d=11 base seeds 1–7 gave rank 1572, and seed 8 gave full rank. No floating point ranks. Both bases' distinguished group U/V long vectors agree, and the two short factors are the same first unit vectors as those of the increment central variation.

## Mathematical all-t conclusion
For d=7, a=9+7t and g=31+24t; for d=11, a=13+11t and g=71+60t. Set m=dg. Long factors of each U/V group are supported only on its own long coordinate block. The central W variation independently covers every long-coordinate block. Thus the local Jacobian really is a direct sum of the base and t increment blocks, after reindexing. Consequently the exact finite certificates, the known characteristic-zero transfer, and the original Grid.spans_of_cell imply mathematically, for every t≥0,

- grank_C(9+7t,217+168t,217+168t)=(31+24t)^2;
- grank_C(13+11t,781+660t,781+660t)=(71+60t)^2.

The identity a+2dg−2=ad² is exact, so the constructed term count equals the dimension-count lower bound. This is computer-assisted mathematical reasoning, **not a new Lean-accepted family yet**.

## Lean implementation
`OriginalGridArmSum.lean.in` includes armSpan_sum, armSpan_repeat, armSpan_reindex, localSpan_of_arms, spans_of_arms, spans_of_base_and_increment and arms_of_covers. It proves the actual three-factor coordinate formula and explicitly routes to the original private LocalSpan and spans_of_cell, rather than assuming an abstract product map is the actual Jacobian. The generator emits full tangent proofs using the original packed GF(3) `checked` and verifies center compatibility. GridD7Family.lean.in and GridD11Family.lean.in connect the families to the exact bounded integer witness formulation. CI is configured to check the original unmodified source in a scratch file with all axiom checks, separate general/d7/d11 jobs. No local Lean executable is present; Actions list zero new runs, so not kernel verified.

## Outstanding
- Get actual CI for generic gluing and all four finite certificates, resolve errors.
- All-prime/uniform d gadget and base proof; finite successes do not imply all primes.
- Existing 7-slice missing exact border conditions, 8-slice tail, all widths and strict rectangles.
- Full original conjecture remains open; no automation stop.
