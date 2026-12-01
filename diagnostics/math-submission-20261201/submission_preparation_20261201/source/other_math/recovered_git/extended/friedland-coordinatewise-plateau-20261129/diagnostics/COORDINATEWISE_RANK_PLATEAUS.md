# Coordinatewise rank plateaus in all three tensor dimensions

There is an exact *symbolic* reduction, independent of any finite
GF(p) rank computation: suppose `3≤a≤b≤c`, `a≤A`,
`b≤B`, and `c≤C`. If the dimension-count generic-rank
values are equal,

$$
\left\lceil\frac{abc}{a+b+c-2}\right\rceil
=\left\lceil\frac{ABC}{A+B+C-2}\right\rceil=r,
$$

then any tangent-spanning configuration with `r` rank-one
summands for the larger format `A×B×C` yields one for the
smaller format `a×b×c`, by simply restricting all three
factor vectors to the first `a,b,c` coordinates.

The proof works because an arbitrary target tensor on the
smaller space can be extended by zeros to the larger space.
Apply the larger tangent-surjectivity hypothesis and then
restrict the three coefficient vectors; the resulting tangent
equation is exactly the smaller one.

Combining this with the already published upstream
`CriticalReduction.bounded_of_witness` and
`R1.generic_of_bounded` gives the EXACT original
`Arxiv.«0805.3777».IsGenericRank [a,b,c] r`.
The proposed standalone Lean declaration is
[`TangentCoordinatewisePlateau.lean`](./TangentCoordinatewisePlateau.lean).
It is not yet kernel-accepted by a new official CI run.

## A finite 3D Pareto-frontier reduction

For any bounded collection of admissible triples, group by
`r_0(a,b,c)`. In each group, keep exactly the coordinatewise
maximal (Pareto nondominated) triples; if these are all proved
tangent-spanning at `r_0`, then every other triple in the finite
collection is proved by projection. This is a finite-poset
argument independent of probabilistic heuristics.

[pareto_rank_anchors.py](./pareto_rank_anchors.py) computes the
resulting exact finite frontier. Examples excluding the defective
`(3,odd,odd)` exception:

| Maximum a | Maximum b | All admissible formats | Remaining anchors |
|---:|---:|---:|---:|
| 5 | 12 | 366 | 213 |
| 5 | 25 | 1,763 | 955 |
| 7 | 14 | 1,219 | 689 |
| 8 | 17 | 2,582 | 1,417 |
| 10 | 16 | 3,563 | 1,932 |

The anchor frontier is **not** automatically solved; its
members remain proof obligations. In particular, as a,b
increase without bound, the number of required anchors
is unbounded. A uniform geometric construction is still
necessary for the complete Friedland conjecture.

The finite algorithm serves to identify proof priorities,
avoid redundant certificates, and make precise why a few
hundred solved finite cases cannot establish the open
conjecture for *all* dimensions.
