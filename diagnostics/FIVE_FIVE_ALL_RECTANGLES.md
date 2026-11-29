# Friedland five-by-five rectangular strip: all critical widths

For complex tensor dimensions `(5,5,c)` with `5≤c≤(5−1)(5−1)=16`,
the dimension-count critical rank is `ceil(25c/(c+8))`.

By the original upstream R1 `generic_of_bounded` lemma, full rank of
an integer tangent Jacobian modulo any prime implies the original
`IsGenericRank [5,5,c]` at the prescribed ceiling.

Six **literal** GF(3) full-row-rank tangent certificates have been
computed at the *right endpoint* of each unresolved rank plateau.
The reproducible standard-library verifier
[`certify_five_five_rectangles.py`](./certify_five_five_rectangles.py)
reconstructs every coefficient from encoded rank-one factors,
constructs a modular right inverse by bitpacked GF3 Gauss–Jordan
elimination, and independently checks all 368,125 entries of
the six products `A*B=I`:

| c | r | A rows×columns | Verified inverse entries |
|---:|---:|---:|---:|
| 6 | 11 | 150×176 | 22,500 |
| 7 | 12 | 175×204 | 30,625 |
| 8 | 13 | 200×234 | 40,000 |
| 10 | 14 | 250×280 | 62,500 |
| 12 | 15 | 300×330 | 90,000 |
| 14 | 16 | 350×384 | 122,500 |

The known published five-slice square proof supplies c=5, and the
published exact critical-boundary theorem supplies c=16. The
mathematically valid third-axis tangent restriction lemma gives:
c=9 from c=10, c=11 from c=12, c=13 from c=14, and
c=15 from c=16, because the target ceilings are unchanged.
Thus all `c=5..16` are covered.

**Mathematical result:** Complete computer-assisted proof for this
one b=5 subfamily. This does NOT extend to arbitrary b or all a.

**Formal status:** The six concrete factor lists and modular identities
are rigorously rechecked by Python integer arithmetic; no new Lean
kernel acceptance or official upstream PR is claimed. This is not
a proof of the complete Friedland conjecture.
