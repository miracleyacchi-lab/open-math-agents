# A parametric non-square family from a 16×16 grid-cell extension

This is a **computer-assisted mathematical construction**, not yet an
all-in-one Lean formalization and NOT the full Friedland conjecture.

## Statement

For every natural number `t≥0`, let

[
 a_t=6+4t,\qquad g_t=5+3t,\qquad m_t=2g_t=10+6t.
]

The explicit local construction below, combined with the published
`SixSliceTensor.Grid.spans_of_cell` theorem, yields

[
\boxed{
\operatorname{grank}(a_t,m_t,m_t)=g_t^2=(5+3t)^2.
}
]

This is a **genuinely unbounded family in the first dimension a as
well as both long dimensions**. For example:

| t | Tensor format | Predicted and achieved generic rank |
|---:|---:|---:|
| 0 | 6×10×10 | 25 |
| 1 | 10×16×16 | 64 |
| 2 | 14×22×22 | 121 |
| 3 | 18×28×28 | 196 |
| 4 | 22×34×34 | 289 |

## Published base

The merged upstream source
[SixSliceCertificate.GridCell](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean)
already has nine literal GF(3) rank-one factor vectors for a
24×26 local tangent Jacobian in mode dimensions 2×2×6.
Its six independent row proofs `GridCell.check0...check5`
are accepted by the pinned Lean environment.

For the distinguished grid point `(0,0)`,
its first two factor vectors are

[
 a_{00}=(1,1),\qquad b_{00}=(2,1).
]

The 5 groups provide ten `U_l(i)` and ten `V_l(j)`
variation columns, and the distinguished point provides
six `W(k)` columns. Full rank is `4·6=24` of 26.

## Exact extension gadget

Add **three new grid groups** and **four new mode-three
coordinates**. The three new groups have factor vectors
`(a_l,b_l,c_l,c'_l)` respectively:

```text
1. (1,0) ; (1,1) ; (2,0,1,1) ; (1,2,1,2)
2. (2,0) ; (0,1) ; (2,1,0,1) ; (1,2,0,0)
3. (2,1) ; (1,0) ; (0,2,2,2) ; (0,0,1,1)
```

All coordinates lie in GF(3). In a local 2×2×4
target block, these groups supply 12 columns,
while variations of the original distinguished grid
point supply the other 4 columns. The **16×16
gadget matrix is invertible modulo 3**. A literal
inverse with all 256 entries checked is encoded
in [FriedlandGridExtensionGadget.lean](./FriedlandGridExtensionGadget.lean),
and reconstructed directly from the factors in
[certify_parametric_grid_growth.py](./certify_parametric_grid_growth.py).

## Why the construction works for *every* t

In the local tangent equation, write the contributions as

[
T(i,j,k)=
\sum_l U_l(i)b_l(j)c_l(k)
+\sum_l a_l(i)V_l(j)c'_l(k)
+a_{00}(i)b_{00}(j)W(k).
]

Embed all old `c_l,c'_l` by zero-padding into the first six
coordinates and the new 4-blocks; in the s-th new block,
give the three new groups the gadget factor vectors supported
**only** in that block. The old first-/second-axis vectors
are unchanged. The special `(0,0)` W variation contributes
one independent column for each new third-axis coordinate.

Thus, after reordering rows by mode-three coordinate block
and columns by the corresponding group and W-variation
supports, the local tangent matrix is EXACTLY the block sum

[
J_t \simeq \operatorname{diag}
 \bigl(J_0,,E,\ldots, E\bigr)
]

with `J_0` a 24×26 full-row-rank base and `E` the
16×16 full-rank gadget, repeated `t` times. This is a
symbolic support statement, valid for arbitrary natural t,
**not an extrapolation from checking t≤9**.

Therefore its row rank is

[
24+16t=4a_t
]

and its column count is `26+16t=4g_t+a_t`.
The upstream `Grid.spans_of_cell` lemma applies to
`d=2, s=1, g=g_t, a=a_t` and produces

[
\operatorname{Spans}(a_t,2g_t,2g_t,g_t^2).
]

Finally, an exact algebraic identity gives

[
a_t+2(2g_t)-2=4a_t
quad\Longrightarrow\quad
\left\lceil\frac{a_t(2g_t)^2}
 {a_t+2(2g_t)-2}\right\rceil=g_t^2.
]

The upper and dimension-count lower bounds agree, proving
the stated generic-rank equality over the complex numbers.

## Verification status

- The old 24×26 local base is present in the already
  merged and kernel-tested upstream proof.
- The fixed gadget factor-derived matrix and a proposed
  exact right inverse have been independently verified
  over GF(3); the 16×16 candidate Lean theorem exists
  but its **new** CI run has not yet been observed.
- Full block support and GF(3) right-inverse identities
  have been independently checked for `t=0..9`.
  These checks are additional tests; the universal
  statement follows from the algebraic direct-sum
  induction above, which still needs **its own Lean
  formalization**.
- This family does **not** cover arbitrary a,b,c. The
  full critical-range Friedland conjecture remains open.

### Next proof obligations

1. Kernel-check the 16×16 literal GF(3) gadget inverse.
2. Formalize the symbolic direct-sum lemma for
   `Grid.LocalSpan` while preserving the distinguished
   0,0 factors `a00,b00`.
3. Combine with the already-merged `spans_of_cell`
   and original `generic_of_bounded`.
4. Generalize the gadget to arbitrary first-axis residue
   classes and strict rectangular formats.
