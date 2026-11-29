# Friedland five-by-five rectangular strip: complete finite GF(3) proof

For all complex tensor dimensions `(5,5,c)` with `5≤c≤16`,
the dimension-count critical rank is `r(c)=ceil(25c/(c+8))`.

Unlike the earlier version of this certificate, **no preexisting
five-slice-square or boundary theorem is needed as an extra seed**:
there are eight literal full-row-rank GF(3) right-inverse certificates,
including both endpoints c=5 and c=16.

The standard-library checker
[`certify_five_five_rectangles.py`](./certify_five_five_rectangles.py)
reconstructs the full literal tensor Jacobian for all eight cases from
108 rank-one factor triples encoded as base-three integer words. It then
computes a right inverse using *exact* packed GF(3) elimination and
independently checks each original row of A*B=I.

| c | Rank r | A dimensions | A·B identity entries |
|---:|---:|---:|---:|
| 5 | 10 | 125×150 | 15,625 |
| 6 | 11 | 150×176 | 22,500 |
| 7 | 12 | 175×204 | 30,625 |
| 8 | 13 | 200×234 | 40,000 |
| 10 | 14 | 250×280 | 62,500 |
| 12 | 15 | 300×330 | 90,000 |
| 14 | 16 | 350×384 | 122,500 |
| 16 | 17 | 400×442 | 160,000 |

**Total: 543,750 exact GF(3) right-inverse coordinates checked.**

The missing widths (9,11,13,15) have the same predicted rank as
the next width (10,12,14,16). Restriction of the last tensor axis
preserves tangent-space spanning with the same rank. Therefore these
four widths follow from the verified anchors and the symbolic
coordinate-truncation lemma.

Mathematically, by the standard tangent criterion and lower bound, this
is a *complete computer-assisted proof of the fixed* `5×5×c`
*subfamily*, for every admissible width c.

## Formal status and next action

These are all exact integers, not probabilistic floating-point
calculations, and the witnesses have been independently verified.
Nevertheless the eight concrete GF(3) matrix identities have NOT
yet been proven in Lean's kernel. The new generator and a
pinned-Lean CI check should be added; any assertions of kernel-accepted
formal proofs before that acceptance would be invalid.

The original Friedland conjecture for arbitrary `a,b,c` is NOT
solved by this fixed-b strip.
