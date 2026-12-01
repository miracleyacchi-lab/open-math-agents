# Exact 7×9×26 generic-rank finite certificate over GF(3)

The user-facing Friedland critical-range formula predicts
`ceil(7·9·26/(7+9+26-2)) = ceil(1638/40) = 41`.

The literal [41 factor triples](./seven_nine_twenty_six_gf3_factors.json)
are encoded as base-three coordinate words (X has 7 digits, Y has 9,
Z has 26). The [self-contained standard-library exact audit](./certify_seven_nine_twenty_six_gf3.py)
reconstructs the entire 1638×1722 tensor tangent matrix modulo three
and confirms rank **1638**, its full output dimension.

This factor assignment was first found by exact C++ bit-sliced
GF(3) elimination, then **independently confirmed** using NumPy
Gauss-Jordan elimination over GF(3) on the full 1638×1722 matrix.
The Python standard-library audit provides a third independent
reproduction route with immutable input factors.

A full-rank integer tangent matrix modulo 3 has a nonzero determinant
minor over ℂ, so the 41-term rank-one sum map has surjective derivative
and dominant image. The dimension-count bound is 41, hence the
complex generic rank of this **single finite tensor format** is 41.

The previous [GF(2) strip](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-rectangular-strip-20261129)
certifies all c=9..25. A random search of 500 GF(2) configurations for
c=26 reached at most rank 1637, but that is NOT a GF(2)
impossibility proof. Changing to GF(3) produced a full-rank witness
immediately. This is analogous to needing a sufficiently suitable
characteristic, not a counterexample to Friedland.

**Formal status:** The full 1638×1722 finite arithmetic is reproducible
and the expected rank follows mathematically. The actual proof of the
finite instance has not been accepted by the pinned Lean kernel.
Neither this single format nor the finite strip proves the unbounded
Friedland conjecture.
