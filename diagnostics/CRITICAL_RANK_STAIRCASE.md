# Exact critical-rank staircase by distance from the boundary

Let `3≤a≤b≤c≤B`, `B=(a−1)(b−1)`,
`d=B−c`, `s=a+b−2` and `D=c+s`.
Then `ab=B+s+1` and `B=c+d`, so
[
ab,c=(B+1)(c+s)-s(d+1).
]
Divide by the positive integer `D=c+s`. Because `B+1`
is an integer and `ceil(N−x)=N−floor(x)` for integer `N`,
we obtain the **exact formula for every critical format**
[
oxed{
 r_0(a,b,c)
 = B+1 -
 leftlfloorrac{(B+1-c)(a+b-2)}{a+b+c-2}ightfloor
}.
]

This identity is **not a proof of the generic-rank conjecture**;
it is a complete elementary theorem about its dimension-count
lower bound. It gives a useful parameter for induction: the
*rank deficit*
[
 k(a,b,c)=leftlfloorrac{(d+1)s}{c+s}ightfloor.
]

At the published critical boundary `c=B` we have `k=0`,
hence `r0=B+1`. The condition `k=0` is equivalent to
`d(a+b−1)<B`. In particular, the band
[
 0le dleleftlfloorrac{B-1}{a+b-1}ightfloor
]
has **constant predicted generic rank `B+1`**. Since the
published boundary tangent proof is surjective, projection
proves the entire band mathematically.

For a fixed a,b, the remaining ranks are grouped by the
integer k rather than by each c. This suggests a possible
induction on k: prove an appropriate anchor whenever k
increases, then use plateau projection for all intermediate
c. Such an induction is still an OPEN obligation because a
general rank-sharp anchor construction has not yet been found.

Examples:
- `a=7,b=9`: B=48, s=14, k=0 for c=45..48.
- `a=b=20`: B=361, k=0 for c=352..361.
- `a=b=100`: B=9801, k=0 for c=9752..9801.
- `a=7,b=9,c=25` and `c=26`: k=8, r0=41 in both cases;
  a verified 7×9×26 tangent therefore projects to c=25.

The [exact plateau generator](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-rectangular-rank-plateaus-20261129/diagnostics/friedland_rank_plateaus.py)
independently evaluates both the original ceiling and this
staircase expression with integer arithmetic. The identity
itself is established by the displayed algebra, not by
sampling any finite range.

The outstanding Friedland problem remains to show *all*
rank-deficit anchors are nondefective for arbitrary
a,b,c in the interior, and to formalize the links in Lean
using the exact original conjecture and standard axioms.
