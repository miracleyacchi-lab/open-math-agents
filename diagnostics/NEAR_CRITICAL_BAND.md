# Infinite near-critical rectangular band from the published boundary theorem

This branch attempts a fully formal Lean proof of the following general
mathematical corollary. Let `3≤a≤b≤c≤B`,
`B=(a−1)(b−1)` and `d=B−c`. If
[
 d(a+b-1)<B,
]
then
[
\left\lceil\frac{abc}{a+b+c-2}\right\rceil=B+1
\quad\text{and}\quad
\operatorname{grank}(a,b,c)=B+1.
]

The arithmetic identity is checked symbolically:
[
abc-B(a+b+c-2)=B-d(a+b-1)>0,
]
[
(B+1)(a+b+c-2)-abc=(d+1)(a+b-2)>0.
]
For `c=B` the result follows from the *already proved published*
`SixSliceBoundary.boundary_witness`, an integer-grid tangent certificate
for all valid a,b. Restrict its factors to the first c third-axis
coordinates; tangent spanning survives this projection. The predicted
rank stays B+1 across exactly the specified strip. Finally apply the
published `R1.generic_of_bounded` to obtain the **original**
`Arxiv.«0805.3777».IsGenericRank` statement.

The strip thickness grows with a,b. All
`c=B-d` with integer `0≤d≤floor((B−1)/(a+b−1))`
are covered, provided `c≥b`. Examples: a=b=10 covers
c=77..81; a=7,b=9 covers c=45..48; a=b=100 covers 9752..9801.

The mathematical proof is complete for this subfamily based solely on
a published boundary theorem and an elementary tensor projection.
The Lean code `NearCriticalBand.lean` is a **new candidate**; it must
be compiled against the exact original upstream R1 and R1.H2.R2
definitions (with the two independent projection / conversion
lemmas) and pass a standard-axiom audit before being claimed
kernel accepted. An unrun CI does not constitute that acceptance.

This infinite subfamily is useful but does **not** cover the strict
interior far from the critical boundary; Friedland's full conjecture
is still open.
