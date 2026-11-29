# All even square sizes in the 3-slice family

The exact finite factors `OLD` (six 3×4×4 rank-one points over GF(3)) and
`EXTRA` (three rank-one points on 3×6×6) are included in
[`certify_three_even_square_seeds.py`](./certify_three_even_square_seeds.py).

The independent exact verifier recomputes the actual tangent and border
Jacobians and their GF(3) right inverses, and checks every entry of
`A*B=I`. The results are:

| Finite obligation | Matrix | Rank | Right-inverse entries checked |
|---|---|---:|---:|
| Base 3×4×4 with 6 points | 48×66 | 48 | 2304 |
| 3×4→3×6 border with 3 new points | 60×69 | 60 | 3600 |
| Full 3×6×6 with 9 points | 108×135 | 108 | 11664 |

For `m=4+2t`, the dimension-count ceiling equals `6+3t` **for every
natural t**. Indeed if `r=6+3t` and `d=2m+1`, then
`d*(r-1) < 3m² ≤ d*r`.

The existing, independently kernel-checked upstream `SixSliceTensor.grow`
and `Cross(3,2,3)` then yield the exact generic rank for **all even m≥4**:

```
grank(3,4+2t,4+2t) = 6+3t
```

This remains valid only when the finite factor certificates are proved
(or accepted as fully reproducible finite arithmetic). The even family
avoids the `(3,2p+1,2p+1)` excluded defective format in Friedland's
statement. No assertion is made for odd squares.

**Formal status:** The finite GF(3) arithmetic and right inverse are
checked independently, but no complete pinned-Lean proof of these exact
three finite maps has been accepted yet. This is an infinite
*computer-assisted mathematical construction*, not a completely
formalized proof of the original Friedland conjecture. The other square
and rectangular families still require proofs.
