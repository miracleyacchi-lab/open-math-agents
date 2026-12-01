# Square tensor formats at the expected rank for every first dimension

**Prepared:** 2026-12-01. **Authorship/provenance:** research developed by @miracleyacchi-lab with ChatGPT assistance; the existing grid assembly and conversion to the original conjecture are credited to their upstream source. This is a mathematical manuscript and formalization handoff. It is not a claim that the complete theorem has passed the Lean kernel, and it has not been submitted as an official proof PR.

## Abstract

For every integer \(a\ge5\), we give an explicit width \(m\ge a\) such that the complex tensor format \(a\times m\times m\) has generic rank equal to its parameter-count ceiling. The construction uses a local grid tangent map with a distinguished central point. For odd short width \(d\), an invertible increment has long dimension \(d\); for every \(d\ge2\), a second increment has long dimension \(2d\). The latter has an explicit quotient inverse. A two-dimensional long-axis base supplies the shared point needed by the original grid construction. The resulting conclusion supplies one width for every first dimension, and two infinite parameterized families; it leaves unrestricted widths and rectangles open.

## 1. Exact statement and definitions

Work over \(\mathbb C\). Write \(\operatorname{Spans}(a,b,c,r)\) for the existence of \(r\) triples \((x_t,y_t,z_t)\in\mathbb C^a\times\mathbb C^b\times\mathbb C^c\) such that the linear map

\[
(u,v,w)\longmapsto
\sum_{t=1}^{r}\bigl(u_t\otimes y_t\otimes z_t+
x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t\bigr)
\]

is surjective onto \(\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^c\). This is the actual derivative of the rank-one sum map; no independent variation of products replaces its three factors.

**Theorem 1 (odd increment family).** Let \(d\ge3\) be odd and \(t\ge0\). Put

\[
H=(d^2-1)/2,\qquad a=d+2+dt,\qquad
g=d+(t+1)H,\qquad m=dg.
\]

Then \(\operatorname{Spans}(a,m,m,g^2)\), and the generic rank is \(g^2\).

**Theorem 2 (two-block increment family).** Let \(d\ge2\), \(t\ge1\), and put

\[
a=2+2dt,\qquad g=d+t(d^2-1),\qquad m=dg.
\]

Then \(\operatorname{Spans}(a,m,m,g^2)\), and the generic rank is \(g^2\). The local increment works over every field of characteristic different from \(2\); the simultaneous grid specialization and generic-rank conclusion here are stated over \(\mathbb C\).

**Corollary 3 (one explicit width for each \(a\ge5\)).** Choose

\[
(d,g)=
\begin{cases}
\bigl(a-2,\ ((a-1)^2-2)/2\bigr),&a\text{ odd},\\
\bigl((a-2)/2,\ d^2+d-1\bigr),&a\text{ even}.
\end{cases}
\]

Then \(m=dg\ge a\), and

\[
\operatorname{grank}_{\mathbb C}(a,m,m)
=g^2
=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

Examples are \((a,m,g^2)=(5,21,49),(6,10,25),(7,85,289),(8,33,121)\). This does not quantify over every \(m\ge a\).

## 2. The local map and the shared point

For two short spaces \(A,B\) of dimension \(d\), a long space \(W\), and \(g\) arms of each kind, consider

\[
\Phi(u,v,w)=\sum_{\ell=0}^{g-1}u_\ell\otimes b_\ell\otimes c_\ell
+\sum_{\ell=0}^{g-1}a_\ell\otimes v_\ell\otimes e_\ell
+p\otimes q\otimes w.
\tag{2.1}
\]

The grid application requires \(a_0=p\), \(b_0=q\), and \(c_0=e_0\): arm zero in the two lists comes from the same rank-one point. The other U and V lists can be indexed independently. Merely constructing a surjective map of the same dimensions without this shared point would not establish the required grid witness.

Choose bases \((p,P_1,\ldots,P_{d-1})\) and \((q,Q_1,\ldots,Q_{d-1})\). On \(W_0=\langle f_0,f_1\rangle\), take

\[
(b_0,c_0)=(q,f_0),\quad (b_j,c_j)=(Q_j,f_1)\ (j>0),
\]

\[
(a_0,e_0)=(p,f_0),\quad (a_i,e_i)=(P_i,f_0+f_1)\ (i>0).
\]

For each short basis cell other than \((0,0)\), its U and V long factors form a basis of \(W_0\): the pairs are \((f_1,f_0+f_1)\), \((f_0,f_0+f_1)\), or \((f_1,f_0)\). At \((0,0)\), the central variation supplies all of \(W_0\). Thus the base is surjective with \(2d^2\) rows and \(2d^2+2\) columns and has the required shared point.

Additional increments use independent long-coordinate blocks and fresh arms. The same \(p,q\) is retained; the coordinates of the single central variation \(w\) are independent across the long blocks. Therefore the enlarged map is the direct sum of the base and the increment maps after coordinate reordering.

## 3. An invertible increment for every odd \(d\)

Write \(d=2h+1\). Partition each short axis into \(h\) coordinate pairs and one singleton. Put \(d\) U arms on each pair of the B axis and \(h\) U arms on its singleton; do the analogous construction for V on the A axis. Each type has \(h(d+1)=H\) arms. Fix \(p,q\) to have value \(1\) at the first coordinate of every pair and at the singleton, and \(0\) at each second coordinate.

### 3.1 Pair-pair cells

On a \(2\times2\times2\) cell, take the two coordinate short factors for U with common long factor \((1,0)\), and the two coordinate short factors for V with common long factor \((0,1)\). The matrix is a permutation matrix.

On a \(2\times2\times3\) cell, take these three U and three V arms, written as (short factor, long factor):

\[
\begin{aligned}
U:&\ ((0,1),(1,1,1)),\ ((1,1),(1,1,0)),\ ((1,0),(1,0,1));\\
V:&\ ((1,0),(0,0,1)),\ ((1,1),(0,1,0)),\ ((0,1),(1,0,0)).
\end{aligned}
\]

With row order \((k,i,j)\) and columns (U arm, i) followed by (V arm, j), the resulting integer \(12\times12\) matrix is unimodular and therefore invertible. A full signed integer right inverse and the coefficient definition are supplied in `UniformOddPairThree.lean`; their product is the identity over \(\mathbb Z\). This certifies invertibility and determinant \(\pm1\); no particular determinant sign is needed here.

Since every odd \(d\ge3\) is \(3+2s\), direct sums of this 3-block and \(s\) copies of the 2-block give an invertible \(2\times2\times d\) cell with \(d\) arms of each kind. Long support is restricted to its assigned summand, so there are no off-diagonal contributions between long blocks.

### 3.2 All singleton cells together

The cross sector consists of every cell involving at least one singleton. Write
\(W=X\oplus Y\oplus Z\), with bases \(x_1,\ldots,x_h\), \(y_1,\ldots,y_h\), and \(z\).

- U singleton arms have long factors \(x_1,\ldots,x_h\); V singleton arms have long factors \(y_1,\ldots,y_h\).
- On B-pair \(j\), use its first short coordinate with every coordinate in \(X\oplus Z\) except \(x_j\), and its second short coordinate with every coordinate in \(X\oplus Z\).
- On A-pair \(i\), use the analogous construction with \(Y\oplus Z\), omitting \(y_i\) only at its first short coordinate.

In A-pair \(i\) times B-singleton, the U arms cover both short coordinates over X, while the V arms cover both over \(Y\oplus Z\), except the first short coordinate at \(y_i\). In A-singleton times B-pair \(j\), exactly the first short coordinate at \(x_j\) is missing. The singleton-singleton cell misses only \(z\). Hence the arm-only matrix consists of distinct coordinate columns and misses exactly \(d\) coordinate rows. On these rows, the central map is an identity matrix indexed by \(x_j,y_i,z\). The full cross sector is invertible.

### 3.3 Compatibility of the local choices

Retain the specified short supports, regard every allowed arm coefficient as a variable, and keep \(p,q\) fixed. Each pair-pair determinant is a nonzero polynomial by §3.1. The determinant of the whole cross sector is nonzero by §3.2. These witnesses need not be the same specialization. Their product is nonzero in the polynomial ring over \(\mathbb C\), so a single specialization makes every determinant nonzero.

Order the cross rows first, then the pair-pair rows, and put the central columns with the cross columns. An arm variation stays within its own short cell. Central columns can also contribute to pair-pair rows, but this lies below the diagonal. The resulting matrix is block lower triangular with invertible diagonal blocks. It is therefore invertible. Its row and column counts are both
\(d^3=2dH+d\).

Combining the base with \(t+1\) such increments proves the local witness for Theorem 1.

## 4. An explicit \(2d\)-dimensional increment for all \(d\ge2\)

Let the long basis be \(f_\ell,g_\ell\), \(0\le\ell<d\), and put \(p=q=(1,\ldots,1)\). Define

\[
\alpha_{i\ell}=\begin{cases}1&i=\ell\ne0,\\0&\text{otherwise},\end{cases}
\quad
\beta_{j\ell}=\begin{cases}2&j=\ell\ne0,\\0&\text{otherwise}.\end{cases}
\]

Start with U arms \((e_j,f_\ell+\beta_{j\ell}g_\ell)\) and V arms \((e_i,\alpha_{i\ell}f_\ell+g_\ell)\) for every short index and \(\ell\). At each cell \((i,j,\ell)\), the two coefficients form the matrix

\[
\begin{pmatrix}1&\alpha_{i\ell}\\\beta_{j\ell}&1\end{pmatrix},
\qquad \det=1-\alpha_{i\ell}\beta_{j\ell}\in\{1,-1\}.
\]

Thus all initial U/V columns form a basis of the target. Call their coordinates \(U_{ij\ell},V_{ij\ell}\).

Replace the \(d\) U arms with \(j=0\) by the \(d-1\) arms \((e_0,f_\ell-f_0)\), \(\ell>0\). Replace the V arms with \(i=0\) by \((e_0,g_\ell-g_0)\), \(\ell>0\). Each type now has \(d^2-1\) arms. Their image is exactly the kernel of the \(2d\) independent quotient coordinates

\[
X_i=\sum_\ell U_{i0\ell},\qquad Y_j=\sum_\ell V_{0j\ell}.
\]

For a central vector \(w=\sum_\ell(x_\ell f_\ell+y_\ell g_\ell)\), inversion of the displayed \(2\times2\) cell matrix gives

\[
X_0=\sum_\ell x_\ell,\quad X_i=X_0-y_i\ (i>0),\qquad
Y_0=\sum_\ell y_\ell,\quad Y_j=Y_0-2x_j\ (j>0).
\]

This quotient map is an isomorphism, with inverse

\[
y_i=X_0-X_i,\quad x_i=(Y_0-Y_i)/2\ (i>0),\quad
x_0=X_0-\sum_{i>0}x_i,\quad y_0=Y_0-\sum_{i>0}y_i.
\]

Given a target, choose its central vector by this inverse and subtract it. The residual lies in the retained-arm image and has a unique expansion there. Consequently the retained arms plus the center give an isomorphism with \(2d^3\) columns and rows. Combining \(t\) such increments with the base proves the local witness for Theorem 2.

## 5. Passage to the original grid and generic rank

Set the original grid parameter \(s=1\). Assign the U list to slots \((\ell,0,0)\), the V list to \((0,\ell,0)\), and identify the common arm zero at \((0,0,0)\). Section 2 supplies exactly the equalities needed at that shared slot; all other used slots are distinct. Formula (2.1) is then exactly `SixSliceTensor.Grid.LocalSpan` at cell \((0,0)\).

The existing `spans_of_cell` lemma produces
\(\operatorname{Spans}(a,gd,gd,g^2)\). Its proof uses relabeling of grid cells, a nonzero product of finitely many determinant polynomials, and the actual derivative assembly. The current upstream definition and proof were read directly; both are **private declarations**, so an external Lean module cannot simply import and call their textual names. A formal submission must use a legitimate same-file integration or an appropriate public bridge while preserving the parent statement.

For both parameterizations,

\[
a+2dg-2=ad^2,\qquad
\frac{a(dg)^2}{a+2dg-2}=g^2.
\]

The tangent spanning witness supplies the generic-rank upper bound, and the dimension count supplies the lower bound. In the existing formal development, `CriticalReduction.bounded_of_witness` and the original generic-rank bridge implement this last connection.

For Corollary 3, use \(d=a-2,t=0\) in Theorem 1 when \(a\) is odd, and \(d=(a-2)/2,t=1\) in Theorem 2 when \(a\) is even. The formulas imply \(m\ge a\), so the ordered square format is valid.

## 6. What has and has not been formally verified

The source manuscript gives proofs for arbitrary parameters, not an extrapolation from the finite audits. The finite audits check actual coefficient matrices and include the \(12\times12\) integer inverse, odd cross sectors, shared parameter specializations, and the explicit quotient inverse in several finite fields. They do not establish unrestricted-width Friedland or the complete Lean theorem.

The formalization must still connect the arbitrary-size pair-pair direct sum, the whole-cross coefficient model, the determinant compatibility, the shared-center base, and the original private grid declarations. `.lean.in` files are insertion drafts and are excluded from the completed Lean module group.

Five recovered helper modules containing ten theorem declarations have now passed a fresh Lean 4.33.1 build and individual axiom audit. They include the fixed integer right-inverse identity and complex surjectivity, arithmetic coverage, an abstract product-map lemma, and ceiling formulas extracted from incomplete templates. The [helper README](../lean_other/README.md) states their exact scopes, and the [immutable verification record](../lean_other/verification/20261201T020925Z/verification.json) records the accepted sources and logs. This strengthens the formal foundation of the manuscript without claiming the remaining arbitrary-size geometric identifications.

The subsequently recovered explicit cross-coordinate action and universal first-axis arithmetic also passed a separate two-module, five-public-theorem check. The [additional helper README](../lean_recovered_extra/README.md) and [verification record](../lean_recovered_extra/verification/20261201T022436Z/verification.json) specify the exact statements. The cross action still requires its finite-index identification with the actual polynomial arm matrix; the arithmetic existence statement alone does not produce geometric witnesses.

A later source-and-log recovery also confirmed historical kernel checks of the actual private grid witnesses for `7×15×15` at 45 points, `7×85×85` at 289 points, and `8×33×33` at 121 points. The [certificate manuscript](SEVEN_SLICE_CERTIFICATE_SUBMISSION.md) pins the exact source commits, workflow jobs and raw axiom logs. These finite instances support particular parameter choices; they do not prove the arbitrary-parameter geometric construction in Lean.

**Official PR disposition.** No new exact eligible proof ID has been established for this one-width-per-first-axis theorem. Its conclusion does not close the existing all-width square target or the unrestricted R3 residual targets. The repository's paper guidance describes papers about a solved problem; therefore this draft is an independent research manuscript until the project accepts a suitable exact theorem or a correctly scoped reduction. No official submission or acceptance is claimed.

## Sources and reproducibility

- Research commit [eddfbcb385cb933c327bd0d465e779ccb841c275](https://github.com/miracleyacchi-lab/open-math-agents/commit/eddfbcb385cb933c327bd0d465e779ccb841c275), with [recovered source manifest](../source/other_math/recovered_git/friedland_grid/MANIFEST.json). The odd proof and later even checkpoint determine the theorem version in this manuscript; older parameter notes are not treated as the latest proof status.
- [Odd increment proof](../source/other_math/friedland_even_cauchy/FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md), [all-d quotient construction](../source/other_math/friedland_even_cauchy/FRIEDLAND_EVEN_GRID_CHECKPOINT.md), and [parameter formulas](../source/other_math/friedland_even_cauchy/UNIVERSAL_GRID_FIRST_AXIS_PARAMETERS.md).
- [Original grid source](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean), blob `673c04b5d83642f872bcde896424ac50edd7ae1e`, first read at upstream `6e235ef60c6eda226038e53a43595abe1f8640d2`. Its blob remains identical at final observed main `e26322f602db05ee63eb5fc67dc7343af1391b23`, as recorded in the [limited final compatibility check](../verification/FINAL_MAIN_COMPATIBILITY.json). This identity check is not a fresh integrated kernel verification of the general construction.
- [Current R3 public witness bridge](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.lean).
- [Submission inventory and remaining proof obligations](../inventory/OTHER_MATH_SUBMISSION_INVENTORY.md).
