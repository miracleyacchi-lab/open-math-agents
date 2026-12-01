# A single perfect-grid square format for every first dimension a≥5

The four local-grid growth constructions for \(d=2,3,4,5\) suggest
a uniform starting-point construction for the **entire** unbounded
first-dimension axis. An elementary arithmetic reduction shows:

> **Universal parameterization.** For every integer \(a\ge5\),
> choose
> \[
> (d,g)=
> \begin{cases}
> (a-2,\ ((a-1)^2-2)/2),& a\text{ odd},\\
> ((a-2)/2,\ d^2+d-1),& a\text{ even}.
> \end{cases}
> \]
> Then \(d\ge2\), \(g\ge1\), the integer formulas are well-defined,
> and
> \[
> \boxed{a+2dg-2=ad^2}.
> \]

**A cleaner equivalent parameterization** (avoiding divisibility
issues) is:

- Every odd \(a\ge5\) is \(a=5+2k\) for \(k\ge0\). Take
  \[
  d=3+2k,\qquad g=2(k+2)^2-1.
  \]
- Every even \(a\ge6\) is \(a=6+2k\). Take
  \[
  d=2+k,\qquad g=d^2+d-1.
  \]

Both satisfy the displayed balance by expansion of polynomials.
Set \(m=dg\). Then automatically
\[
\boxed{
\left\lceil\frac{a m^2}{a+2m-2}\right\rceil=g^2
}
\]
because the denominator is exactly \(ad^2\).

The published \`SixSliceTensor.Grid.spans_of_cell\` lemma has
this exact output:
\[
\text{full local tangent span on }\mathbb C^{d\times d\times a}
\text{ with }2g-1\text{ specially supported points}
\quad\Longrightarrow\quad
\operatorname{Spans}(a,dg,dg,g^2).
\]

Therefore, a **uniform construction of a single local grid-cell
certificate** of full row rank \(ad^2\) for the above parameters
would prove a nondefective square tensor format
\((a,m,m)\) for **every first dimension a≥5**, not just finitely
many a or a fixed residue class.

The local tangent derivative matrix is always exceptionally close
to square, having exactly
\[
\boxed{ad^2\text{ rows and }ad^2+2\text{ columns}}
\]
since the special U/V-variation column count is
\(2dg+a=ad^2+2\).

### Exact known bases illustrating the parameterization

| a | d | g | m=dg | local matrix | Source |
|---:|---:|---:|---:|---|---|
| 5 | 3 | 7 | 21 | 45×47 | newly verified GF3 base |
| 6 | 2 | 5 | 10 | 24×26 | published Lean GridCell |
| 7 | 5 | 17 | 85 | 175×177 | Lean-accepted run 46183422419 |
| 8 | 3 | 11 | 33 | 72×74 | Lean-accepted run 46203809329 |
| 10 | 4 | 19 | 76 | 160×162 | newly verified GF3 base |
| 12 | 5 | 29 | 145 | 300×302 | new GF3 growth |

The missing cases (such as a=9, a=11, a=13, etc.)
still need a **uniform all-d local-rank proof**; finite
arithmetic and the handful of seeds above cannot establish
their existence.

Moreover, one square format for each a does not settle
Friedland's conjecture at all admissible widths b,c
(in particular strict rectangles). A separate all-width/
all-rectangle induction is still required.

## Growth balance unifies the four constructions

For a grid with short mode length d, each new rank
block adds \(\Delta a\) third-mode coordinates and
\(\Delta g\) U/V groups. For rank-sharpness one must have
\[
\boxed{(d^2-1)\Delta a=2d\,\Delta g}.
\]
The primitive positive solutions are
\[
(\Delta a,\Delta g)=
\begin{cases}
(2d,\ d^2-1),&d\text{ even},\\
(d,\ (d^2-1)/2),&d\text{ odd}.
\end{cases}
\]
Our previously verified *fixed* GF3 increments correspond to
\(d=2:(4,3)\), \(d=3:(3,4)\),
\(d=4:(8,15)\), and \(d=5:(5,12)\).

These are not merely observed numerical coincidences;
the balance identity gives them symbolically for every d.
**What remains unproved** is an invertible local gadget
and a suitable base simultaneously for every d, and the
unrestricted square/rectangle cases of the original conjecture.
