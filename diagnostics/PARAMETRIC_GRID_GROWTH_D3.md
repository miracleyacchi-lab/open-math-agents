# A second unbounded first-dimension square-tensor family (grid d=3)

**Mathematical statement, with complete finite-field data and a symbolic
direct-sum growth argument:** For every \(t\in\mathbb N\), put
\[
a_t=8+3t,\quad g_t=11+4t,\quad m_t=3g_t=33+12t.
\]
The following is an exact computer-assisted construction of
\[
\boxed{\operatorname{grank}_{\mathbb C}(a_t,m_t,m_t)=g_t^2=(11+4t)^2.}
\]
This is a partial infinite family, **not** a proof of Friedland's general
conjecture for all a,b,c. Full Lean formalization of the new growth
induction is pending.

## Pinned, independently kernel-tested base

The 8×33×33 local grid proof was checked against the **original private**
\`SixSliceTensor.Grid.spans_of_cell\` in fork
[GitHub Actions run 46203809329](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203809329).
Its actual 21 rank-one points for a local 8×3×3 Jacobian are pinned
unchanged in [eight_33_points.json](./eight_33_points.json). The
base Jacobian has 72 rows, 74 columns and full row rank modulo 3.
The distinguished base group's short factors are
\[
a_{00}=(0,2,2),\quad b_{00}=(2,2,2)
\]
over \(\mathbb F_3\).

## A fully explicit 27×27 increment

Add four new grid groups and three new third-mode coordinates. Their
four local quadruples \((a_l,b_l,c_l,c'_l)\), over \(\mathbb F_3\), are:

| \(l\) | \(a_l\) | \(b_l\) | \(c_l\) | \(c'_l\) |
|---:|---|---|---|---|
| 1 | (2,2,1) | (0,2,1) | (1,2,1) | (2,2,1) |
| 2 | (0,2,1) | (0,1,1) | (1,0,1) | (2,1,0) |
| 3 | (1,0,1) | (1,2,1) | (2,0,0) | (2,0,1) |
| 4 | (0,1,0) | (1,0,1) | (0,1,2) | (0,2,0) |

For each target coordinate \((i,j,k)\in\{0,1,2\}^3\),
the 27 derivative columns comprise the three distinguished
\(W_k\)-columns with coefficients \(a_{00,i}b_{00,j}\), the twelve
\(U_{l,i}\)-columns with coefficients \(b_{l,j}c_{l,k}\), and
the twelve \(V_{l,j}\)-columns with coefficients \(a_{l,i}c'_{l,k}\).
They form a 27×27 matrix \(E\). The fixed integer words specifying
\(E\), its proposed inverse, and the literal equation \(EE^{-1}=I\)
are in [FriedlandGridExtensionGadget27.lean](./FriedlandGridExtensionGadget27.lean).
Independently, [certify_parametric_grid_growth_d3.py](./certify_parametric_grid_growth_d3.py)
recomputes all 729 entries of the equation over \(\mathbb F_3\)
directly from the displayed factors.

## Why infinitely many t follow

Preserve all 21 original local factors in the first eight
coordinates of the third mode, padding with zeros beyond that block.
For each new three-coordinate block, introduce precisely four
new groups with the displayed \((a_l,b_l,c_l,c'_l)\) supported only
in their own block. The distinguished \(W\)-variation is independent
at **each** third-coordinate position, old or new.

Consequently, after a simultaneous permutation of row/column blocks,
the local tangent Jacobian has an explicit block diagonal
structure
\[
J_t\simeq J_0\oplus
  \underbrace{E\oplus\cdots\oplus E}_{t\text{ copies}},
\]
where \(J_0\) has shape \(72\times74\) and full row rank;
\(E\) is the invertible 27×27 matrix above. The two surplus
columns lie entirely in the old block. Every off-block
entry is zero **by construction of the vector supports**;
the argument is valid for arbitrary \(t\), not merely the
finite range used for regression tests.

Thus the local Jacobian has
\[
72+27t=9(8+3t)=9a_t
\]
independent rows and \(74+27t\) columns, exactly the condition
required by the published private \`Grid.spans_of_cell\` theorem
for \(d=3,s=1,g=11+4t,a=8+3t\). That theorem assembles the
local witness to yield
\[
\mathrm{Spans}(a_t,3g_t,3g_t,g_t^2).
\]

The critical parameter-count rank agrees:
\[
a_t+2m_t-2=9a_t
\quad\Longrightarrow\quad
\left\lceil\frac{a_tm_t^2}{a_t+2m_t-2}\right\rceil
=\left\lceil\frac{a_t(3g_t)^2}{9a_t}\right\rceil=g_t^2.
\]

## Finite validation and the formal gap

The standalone exact GF(3) checker independently rebuilt **full local
tangent matrices**, checked their support decomposition and generated
right inverses for \(t=0,1,\ldots,7\):

| t | \(a_t\) | \(m_t\) | Rank \(g_t^2\) | Local Jacobian shape |
|---:|---:|---:|---:|---|
| 0 | 8 | 33 | 121 | 72×74 |
| 1 | 11 | 45 | 225 | 99×101 |
| 2 | 14 | 57 | 361 | 126×128 |
| 3 | 17 | 69 | 529 | 153×155 |
| 4 | 20 | 81 | 729 | 180×182 |
| 5 | 23 | 93 | 961 | 207×209 |
| 6 | 26 | 105 | 1225 | 234×236 |
| 7 | 29 | 117 | 1521 | 261×263 |

**Mathematical proof status:** the general all-t direct-sum
argument above plus fixed exact GF(3) certificates and the
published grid-gluing theorem yields the stated subfamily.
**Formalization status:** the new 27×27 Lean theorem and the
symbolic all-t assembly lemma are not both yet kernel
accepted. No new CI run has been observed, so the new code
cannot be described as having passed Lean.

The problem for arbitrary \(a,b,c\), in particular strict
rectangles and noncongruent square widths, remains **open**.

## Next universal step

A new \(d\)-local grid can be expanded whenever an exact
gadget exists with \(d^2\Delta a\) target rows and
\(2d\Delta g+\Delta a\) derivative columns; the necessary
balance is
\[
(d^2-1)\Delta a=2d\Delta g.
\]
For \(d=2\), \((\Delta a,\Delta g)=(4,3)\).
For \(d=3\), \((\Delta a,\Delta g)=(3,4)\).
The present two constructions therefore suggest proving a
**uniform arbitrary-d gadget theorem**, which could cover
many more first-axis arithmetic progressions. Its existence
for every \(d\) and the remaining strict rectangular
formats is still a separate, unproved obligation.
