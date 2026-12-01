# 4×m×m square tensors: exact finite witnesses and the infinite consequence

For every m≥4 the predicted generic rank is
[
r(4,m)=\left\lceil\frac{4m^2}{4+2m-2}\right\rceil
=\left\lceil 2m-2+\frac{2}{m+1}\right\rceil=2m-1.
]

## Four exact finite certificates

The complete literal data and a pure-standard-library independent
Gauss–Jordan right-inverse verifier are in
[certify_four_square_all_seeds.py](./certify_four_square_all_seeds.py).
Its six cases are:

| Field | Tangent/border | Rows×columns | Full row rank |
|---|---|---:|---:|
| GF(2) | Base 4×4×4, r=7 | 64×84 | 64 |
| GF(2) | 4×4→4×6 border, extra=4 | 80×92 | 80 |
| GF(2) | Direct extension 4×6×6, r=11 | 144×176 | 144 |
| GF(3) | Base 4×5×5, r=9 | 100×126 | 100 |
| GF(3) | 4×5→4×7 border, extra=4 | 96×108 | 96 |
| GF(3) | Direct extension 4×7×7, r=13 | 196×234 | 196 |

The verifier independently reconstructs the tensor and boundary Jacobians
from the supplied factor triples, uses exact integer arithmetic modulo
the stated prime, generates modular right inverses and checks *every*
entry of each A×B=I identity. It does not use random searches.

Because the tangent and border matrices have integer entries, full
row rank modulo a prime implies full row rank over the complex numbers
(nonzero determinant minor). Therefore these provide exact mathematical
witnesses for `Spans 4 4 4 7`, `Border 4 4 2 7 4`,
`Spans 4 5 5 9`, and `Border 4 5 2 9 4`.

## Deduction of infinitely many formats

The existing formally proven `SixSliceTensor.grow` theorem states:
`Spans(a,d,d,r) + Border(a,d,2,r,a) + Cross(a,2,a) → Spans(a,d+2t,d+2t,r+at)`.
The general `Cross(a,2,a)` auxiliary lemma was separately kernel
accepted in [run 46154267230](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46154267230).

Applying these results to the two finite seed pairs gives, for all t≥0,

[
Spans(4,4+2t,4+2t,7+4t),\qquad
Spans(4,5+2t,5+2t,9+4t).
]

The ranks are exactly `2m−1`, so all even and odd `m≥4`
are covered, not merely finitely many tested dimensions. The
upstream `CriticalReduction.bounded_of_witness` and
`R1.generic_of_bounded` convert this spanning conclusion to
the original `IsGenericRank [4,m,m] (2*m-1)`.

Thus the *mathematical computer-assisted proof* for the entire
`4×m×m` square family follows from the four exact finite
certificates and already established general lemmas. This is
**not yet a complete Lean formalization of the new four witnesses**.
The new code, CI, and future formal module must be accepted by
the pinned Lean kernel before it is described as formally proved.

The larger Friedland conjecture for arbitrary a,b,c remains open,
including square families for other a and strict rectangular formats.
