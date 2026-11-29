# Explicit 7×9×c exact GF(2) tangent certificates, 9≤c≤25

All **17 formats** `7×9×c` for `c=9,10,...,25` have literal
rank-one factor witnesses with exactly
`r(c)=ceil(63*c/(c+14))` points. Each complete 7×9×c tangent
Jacobian is reconstructed and checked at full row rank `63*c`
over GF(2) by the independent exact [audit](./certify_seven_nine_rectangular_strip.py).
The [factor JSON](./seven_nine_rectangular_strip_factors.json) gives every
literal factor.

For c=9 the 25 points are the exact old 7×9×9 witness from the five-leaf
Lean verification chain (the parent four-way reduction is merged upstream
as [PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794)).

For c=10 an exact **27-point** witness is obtained by giving each old
third-axis factor a possibly nonzero new coordinate and adding two new
points. The full 630×702 Jacobian has rank 630. The 630 right-inverse
basis columns are explicitly reconstructed and checked, equivalent to
396,900 GF(2) identity entries.

For c=11, adding one further point and modifying the existing third
vectors gives a 28-point full 693×756 Jacobian.

The process then extends to c=23, adjusting third-axis factors and
adding zero, one or two points as dictated by the ceiling. The 7×9×24
step **could not be completed with the old first/second factors frozen**;
it was separately reseeded with 40 new triples, giving a full-rank
1512×1600 Jacobian. c=25 extends this new base with one more point.
Full GF(2) right inverses are checked for c=10,11,24,25.

## Why the nonzero-coordinate lift matters

A special *zero-padded* scheme keeping the old 25 third factors zero
on the new slice and adding only two points **cannot** succeed at c=10:
at most 25+2*(7+9+1)=59 directions affect its 63-dimensional
new slice. See [the exact obstruction](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-oneaxis-rectangular-obstruction-20261129).
The successful witness allows the 25 old third factors to acquire
0/1 coefficients on the new coordinate, thereby changing the
available tangent variations.

## Formal scope

Full modular tangent row rank implies a nonzero integral minor, hence
surjectivity over ℂ and dominance of the corresponding rank-one sum
map. With the usual dimension lower bound this proves the single
finite generic-rank equality in each listed format.

These are **computer-assisted mathematical finite certificates**,
not yet all individually accepted by the pinned Lean kernel.
No general rectangular induction in a,b,c has been proved. This particular GF(2) strip stops at c=25; a **separate GF(3) full-rank finite witness for c=26** is now available in [the 7×9×26 branch](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-twenty-six-gf3-20261129). The full conjecture remains open.
