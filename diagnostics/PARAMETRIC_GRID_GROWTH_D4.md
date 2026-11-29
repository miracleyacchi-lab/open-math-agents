# Third unbounded first-axis square family: 4×4 local grid

For all natural \(t\ge0\), write
\[
a_t=10+8t,\qquad g_t=19+15t,\qquad m_t=4g_t=76+60t.
\]
A new exact GF(3) local rank construction combined with the
published \`SixSliceTensor.Grid.spans_of_cell\` theorem gives the
computer-assisted mathematical assertion
\[
\boxed{\operatorname{grank}_{\mathbb C}(a_t,m_t,m_t)=g_t^2=(19+15t)^2}.
\]
**The new data and uniform induction are not yet Lean kernel-accepted.
This does not solve the full Friedland conjecture.**

The literal certificate is
[certify_parametric_grid_growth_d4.py](./certify_parametric_grid_growth_d4.py),
which uses **no external Python packages**, fixed GF(3) base-three
factor words, reconstructs the actual local derivative matrix,
performs exact GF(3) Gaussian elimination, and checks the original
matrix times its computed right inverse equals the identity.

## Fixed initial cell and increment

At \(t=0\) take \(d=4,\ s=1,\ a_0=10,\ g_0=19\). Thirty-seven
rank-one factor points with the required U/V support conditions
produce a **160×162 full-row-rank** local tangent Jacobian.
The 19 U-groups and 19 V-groups share the distinguished point
whose two short factor vectors are \((1,1,1,1)\) and \((1,0,0,2)\).

One growth increment adds eight third-mode coordinates and fifteen
new U/V groups. Fifteen explicit local factor quadruples
\((a_l,b_l,c_l,c'_l)\), encoded in the Python file, produce
a **128×128 invertible matrix** \(E\) over \(\mathbb F_3\).
The program constructs an exact right inverse and checks all
**16,384** entries of \(EE^{-1}=I\). This is an actual certificate
with the distinguished old factors matched by invertible short-mode
coordinate transformations; using an unmatched gadget fails by two
rows, so the matching is essential.

## Symbolic all-t argument

Old long factor vectors are supported only in the original first
ten coordinates. Each new group has its long factors supported
only in its own fresh eight-coordinate block. The distinguished
point contributes a separate W variation to every long-axis
coordinate. Hence, after reordering rows and columns, the local
Jacobian is
\[
J_t\simeq J_0\oplus
\underbrace{E\oplus\cdots\oplus E}_{t\text{ copies}},
\]
with \(J_0\) of shape 160×162. It therefore has
\(160+128t=16(10+8t)\) independent rows. The published
\`Grid.spans_of_cell\` gluing lemma with \(g=19+15t\) and
\(d=4,s=1\) yields \(\mathrm{Spans}(a_t,4g_t,4g_t,g_t^2)\).

The parameter-count denominator satisfies
\[
a_t+2m_t-2=16a_t.
\]
Consequently the lower bound is precisely
\[
\left\lceil\frac{a_tm_t^2}{a_t+2m_t-2}\right\rceil
=\left\lceil\frac{a_t(4g_t)^2}{16a_t}\right\rceil=g_t^2.
\]
This establishes the desired equality using the exact local
certificates and the direct-sum construction.

## Independent finite regressions

| \(t\) | Tensor dimensions | Claimed generic rank | Local GF(3) Jacobian |
|---:|---|---:|---|
| 0 | 10×76×76 | 361 | 160×162 |
| 1 | 18×136×136 | 1,156 | 288×290 |
| 2 | 26×196×196 | 2,401 | 416×418 |
| 3 | 34×256×256 | 4,096 | 544×546 |

The direct matrices and full right inverses for all four
have been independently checked. The small-\(t\) tests
are *not* the justification for the universal statement;
the block-support induction above is.

### Formalization still required

Produce a Lean-kernel proof of the 160×162 and 128×128 local
certificates, including exact factor-to-matrix matching, and
formalize the all-t direct sum in the **same private**
\`SixSliceTensor.Grid.LocalSpan\` predicate before calling the
new family formally certified. Cases not covered by these
arithmetic progressions, especially strict rectangles, remain open.
