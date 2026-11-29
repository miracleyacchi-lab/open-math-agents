# Zero-padding obstruction for the 7×9×9 → 7×9×10 rectangular step

The desired critical ranks are 25 at `(7,9,9)` and 27 at
`(7,9,10)`. The original 25-point full tangent witness is already
recorded by the five-leaf GF(2) certificate and its kernel-checked
reductions, including upstream [PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794).

A tempting induction would embed each old third factor `z_t∈ℂ⁹` into
`ℂ¹⁰` with zero new coordinate, and append exactly two new rank-one
points. This **cannot** yield a surjective tangent map, regardless of
the numerical values of the old and new factors.

## Exact proof

Project the tangent Jacobian of the 27-term sum to the additional
third-axis slice, a `7×9` matrix space of dimension 63.

For each old padded point, variations of the first and second factors
contribute zero to this slice, since its third-factor coordinate is zero.
Only the new third-coordinate variation contributes, giving at most
**one direction per old point**, total at most 25.

For each of the two extra points, the new slice receives only the
first-factor variation (at most 7 directions), second-factor variation
(at most 9 directions), and the scalar third-coordinate variation
(at most 1 direction). Even without exploiting linear dependencies,
each contributes at most 17.

Thus the entire projected tangent image lies in a space of dimension
at most
[
25+2(7+9+1)=59<63=7\cdot9.
]

If the full 7×9×10 tangent were surjective, so would be its projection
to that 63-dimensional slice; contradiction. Equivalently, the general
necessary condition for this zero-padded one-axis extension is
`old + extra*(a+b+1) ≥ a*b`. Here `extra ≥ 3`, whereas the sharp
critical ranks allow `27-25=2` extra terms.

This is a **mathematical obstruction to the particular staged ansatz**,
not a counterexample to the Friedland conjecture. A proof at 27 terms
must change the old points' third-coordinate extensions, reconfigure
the old factors, or use a different global arrangement.

The [Lean diagnostic](./OneAxisRectangularObstruction.lean) formalizes
the parameter dimension inequality and its concrete arithmetic.
It does not yet formalize every coefficient of the projection map,
so its statement must not be inflated into an accepted proof about
the actual tensor Jacobian. No Lean-kernel verdict for this new
diagnostic has yet been received.

For comparison, this resembles the previously verified obstruction to
an insufficient six-point width-two `Cross(7,2,6)` construction at
the 7×83→7×85 critical jump: a failure of a restricted recurrence
is not a failure of generic-rank equality.
