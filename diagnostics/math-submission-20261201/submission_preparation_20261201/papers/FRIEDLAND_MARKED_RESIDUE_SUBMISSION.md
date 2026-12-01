# Restricted tensor tangents with a number of marks congruent to zero or one

**Prepared:** 2026-12-01. **Authorship/provenance:** research developed by @miracleyacchi-lab with ChatGPT assistance; the public annihilator and block-gluing bridges remain credited to their upstream source. This manuscript combines the earlier \(m=k+1\) construction with its residue-class extension. It records a mathematical proof and the exact remaining formalization obligations. The complete theorem has not been Lean-kernel accepted or officially submitted.

## Abstract

Let \(k\ge2\) and \(k\le m\le\min(a,b)\), with \(m\equiv0\) or \(1\pmod k\). We construct a surjective restricted tangent map on \(\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^k\) using \(m\) points with all three variations and additional points with only the third variation. The sufficient number of points is exactly
\(r_0=ab-\lfloor m(a+b-2)/k\rfloor\).
A first-order perturbation detects the kernel of a coordinate specialization. The residue condition permits marked blocks of sizes \(k\) and at most one block of size \(k+1\), avoiding an unresolved cross rectangle. Existing simultaneous specialization then glues the local result into ordinary tangents on \(a\times b\times kh\). This gives explicit infinite generic-rank families, without claiming all residual tensor formats.

## 1. Definition and theorem

All vector spaces and pairings are over \(\mathbb C\). The pairing below is bilinear, with no complex conjugation. For \(r\) point labels and a marked subset \(M\) of cardinality \(m\), define the restricted tangent map by

\[
\mathcal T(u,v,w)=
\sum_{t\in M}\bigl(u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t\bigr)
+\sum_{t=1}^{r}x_t\otimes y_t\otimes w_t.
\tag{1.1}
\]

Every point has an independent third-factor variation. Only marked points have first- and second-factor variations. Unmarked points are not extra free matrix entries: they contribute actual rank-one products \(x_t\otimes y_t\).

**Theorem 1 (local marked residue theorem).** Suppose

\[
k\ge2,\qquad k\le m\le\min(a,b),\qquad
m=qk+\delta,\quad q\ge1,\quad\delta\in\{0,1\}.
\]

Set

\[
r_0=ab-\left\lfloor\frac{m(a+b-2)}k\right\rfloor.
\]

For every integer \(r\ge r_0\), there is a choice of factors for which (1.1) is surjective. Moreover \(r_0\ge m\). Equivalently, one can assume \(r\ge m\) and
\(k(ab-r)\le m(a+b-2)\), with the subtraction interpreted in \(\mathbb Z\).

Stating the threshold by \(r_0\) removes ambiguity about truncated natural-number subtraction. The equivalence follows by division by the positive integer \(k\). To check \(r_0\ge m\), use \(m\le a,b\) to obtain

\[
m(a+b-2)\le2ab-2m\le k(ab-m).
\]

**Theorem 2 (ordinary tangent after gluing).** Under the hypotheses of Theorem 1, suppose \(h\ge1\) and \(mh\le r\). Then the ordinary derivative of a sum of \(r\) rank-one tensors spans \(\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^{kh}\).

If additionally \(3\le a\le b\le kh\) and

\[
r=\left\lceil\frac{abkh}{a+b+kh-2}\right\rceil,
\]

the complex generic rank of this ordered format is \(r\), by the existing dimension lower bound and tangent-witness bridge. Permuted examples require the corresponding reindexing; an ordered hypothesis is not silently discarded.

## 2. A perturbation lemma

Let \(U,Y,Z\) be finite-dimensional spaces, \(A(\varepsilon):U\to Y\) a polynomial linear map, and \(L:Y\to Z\) a fixed linear map. Assume

\[
LA(0)=0,\qquad
\ker A(0)\cap\ker(LA'(0))=\{0\}.
\tag{2.1}
\]

The map

\[
B(\varepsilon)=\left(A(\varepsilon),\frac{LA(\varepsilon)}{\varepsilon}\right)
\]

is polynomial because every coordinate of \(LA(\varepsilon)\) has zero constant coefficient. Its value at zero is \((A(0),LA'(0))\), which is injective by (2.1). Some maximal minor of \(B\) is therefore a nonzero polynomial. Choose \(\varepsilon\ne0\) away from its finite zero set. At such a parameter, \(B\) is injective, while \(\ker B(\varepsilon)=\ker A(\varepsilon)\). Thus \(A(\varepsilon)\) is injective.

Only finitely many blocks occur in any instance. Each successful block has a nonzero determinant polynomial, so distinct valid parameters can either be used independently or replaced by one parameter outside the union of all their finite exceptional sets.

## 3. Marked equations and the domain of the annihilator

Choose pairwise distinct scalars \(t_i\) for all \(m\) marked labels and put
\(z_i=(1,t_i,\ldots,t_i^{k-1})\). Every subset of at most \(k\) such vectors is linearly independent. Set \(x_i=y_i=e_i\) for marked points. An annihilator of (1.1) is a matrix of vectors \(H_{ij}\in\mathbb C^k\). The marked variations imply

\[
H_{ii}=0,\qquad z_i\cdot H_{ij}=0\text{ if }i<m,
\qquad z_j\cdot H_{ij}=0\text{ if }j<m.
\tag{3.1}
\]

Each additional product sample \((x,y)\) imposes the vector equation
\(\sum_{i,j}x_i y_jH_{ij}=0\).

Write \(a=m+d\), \(b=m+e\). Use \(de\) exterior coordinate products to kill the exterior-by-exterior entries. Partition the marked labels into \(q\) groups: all have size \(k\), except a single size-\(k+1\) group when \(\delta=1\). We next kill every ordered marked square and cross rectangle independently.

## 4. Squares inside one marked group

### 4.1 A group of size \(k\)

Choose a distinguished label \(0\). For each \(i,j\ne0\), \(i\ne j\), use

\[
x=e_i+\varepsilon e_0,\qquad y=e_j+\varepsilon e_0.
\]

There are \((k-1)(k-2)\) samples. At zero, every selected entry vanishes; the remaining off-diagonal entries lie in row or column zero. Project the sample equation onto \(z_i\) and \(z_j\). These projections vanish at zero on the entire domain (3.1). On the kernel at zero, the derivatives are respectively
\(z_i\cdot H_{0j}\) and \(z_j\cdot H_{i0}\).
Each missing entry receives \(k-2\) distinct new marked vectors in addition to its two existing endpoint vectors. These \(k\) vectors are independent, so the derivative detects the entire kernel. Section 2 applies. When \(k=2\), the two endpoint conditions already kill all off-diagonal entries.

### 4.2 The possible group of size \(k+1\)

Use indices modulo \(m'=k+1\). Select all ordered pairs except \(j=i,i+1,i+2\), and take

\[
x=e_i+\varepsilon e_{j-1},\qquad
y=e_j+\varepsilon e_{i+2}.
\]

At zero, the kernel is supported on \((i,i+1)\) and \((i,i+2)\). Projecting onto \(z_i\) and \(z_j\) gives derivative equations
\(z_i\cdot H_{j-1,j}\) and \(z_j\cdot H_{i,i+2}\), since the other derivative term is killed by (3.1). Each missing entry gets exactly \(m'-3=k-2\) distinct new vectors outside its endpoints. Again the derivative kernel is zero. The number of samples is
\(m'(m'-3)=m'(m'-1)(k-2)/k\).

The proof uses only independence of any \(k\) marked vectors. The same global Vandermonde choice works in all groups; separate incompatible choices of the \(z_i\) are not assumed.

## 5. Cross rectangles and the allocation proof

The row and column marked groups have disjoint label sets. First consider \(k\) rows and \(q'\in\{k,k+1\}\) columns, with vectors \(Z_i,W_j\). Every entry already annihilates its two endpoint vectors. In each column \(j<k\), omit rows \(j\) and \(j+1\pmod k\); if \(j=k\), omit rows \(0,1\). Select every other cell. There are \(q'(k-2)\) selected cells.

For a selected cell \((i,j)\), assign one omitted cell \((u,j)\) in its column and one omitted cell \((i,v)\) in its row, and take

\[
x=e_i+\varepsilon e_u,\qquad y=e_j+\varepsilon e_v.
\]

On the zero-parameter kernel, projection of the derivative onto \(Z_i\) is \(Z_i\cdot H_{uj}\), while projection onto \(W_j\) is \(W_j\cdot H_{iv}\). The other first-order term in each projection is zero by (3.1). A missing cell needs \(k-2\) new equations. Distinct sources in a column give distinct row vectors, distinct sources in a row give distinct column vectors, and the two label sets are disjoint. Combined with the two endpoints, exactly \(k\) distinct independent vectors suffice.

For \(k\times k\), allocate all \(k-2\) column sources to the first omitted row of that column. In each row, its \(k-2\) selected sources then fill the remaining omitted cell.

For \(k\times(k+1)\), let the number of column sources sent to the first omitted row be

\[
x_0=k-2,\qquad x_j=k-1-j\ (1\le j<k),\qquad x_k=0.
\]

The remaining \(k-2-x_j\) go to the second omitted row. Every per-cell allocation lies between \(0\) and \(k-2\). Rows \(0,1\) each have three omitted cells and receive \(2k-4\) column equations, leaving demand \(k-2\); each other row has two omitted cells and receives \(k-3\), leaving demand \(k-1\). These are exactly the numbers of selected cells in the corresponding rows. Allocate each row's distinct selected sources to the remaining slots. This realizes the necessary independent equations at every missing cell.

The transpose follows by interchanging the two short axes. The case \(k=2\) has no selected cells and all missing entries already vanish from their endpoint constraints. Since the partition has at most one size-\(k+1\) group, no \((k+1)\times(k+1)\) cross rectangle is required. This is where the residue hypothesis is used.

## 6. Exterior arms, including mixed orientations

After the marked square and exterior rectangle vanish, tag each of the \(d+e\) exterior coordinates by its axis. A sample with the same marked part \(v\) on both axes and exterior coefficients \(p\) on their tagged axes gives

\[
\sum_{i,\ell}v_i p_\ell H_{i,\ell}=0,
\tag{6.1}
\]

where \(H_{i,\ell}\) denotes the relevant marked-exterior arm on either axis. Its endpoint constraint is \(z_i\cdot H_{i,\ell}=0\). All extra inner or exterior-by-exterior products vanish by the earlier steps, so (6.1) holds even when a tagged group mixes both orientations.

For a size-\(k\) marked group, use \(k-1\) samples for each exterior label: marked part \(e_i+\varepsilon e_0\), \(i=1,\ldots,k-1\), and exterior coefficient \(1\). The equations are \(H_i+\varepsilon H_0=0\). Project onto \(z_i\); together with \(z_0\cdot H_0=0\), these kill \(H_0\), then every arm.

For the possible size-\(k+1\) group, partition the exterior labels into full groups of size \(k\) and one remainder of size \(s<k\). On a full group put

\[
w_i=(1,i+1,0,\ldots,0),\quad
p_{i,1}=e_1-(i+1)e_0,\quad
p_{i,\ell}=p_{i,1}+e_\ell\ (2\le\ell<k).
\]

The \(k-1\) vectors \(p_{i,\ell}\) form a basis of \(w_i^\perp\), and
\(p_{i,\ell}\cdot w_j=j-i\ne0\) for \(j\ne i\). Use marked part
\(e_i+\varepsilon e_{i+\ell\bmod(k+1)}\) and exterior coefficients \(p_{i,\ell}\).
At zero, the kernel is \(H_{i,s}=w_i[s]h_i\), with \(z_i\cdot h_i=0\). Projected derivatives give a nonzero scalar times \(z_i\cdot h_j\). Every \(j\) gets \(k-1\) distinct source vectors in addition to \(z_j\), so the kernel vanishes. The sample count is \((k+1)(k-1)\) per full group.

For a remainder of size \(1\le s<k\), use marked parts \(e_i+\varepsilon e_0\), \(i=1,\ldots,k\), separately at each exterior label. The projected derivative kills the remaining row zero because \(z_1,\ldots,z_k\) are independent. The count is
\(ks=\lceil (k+1)(k-1)s/k\rceil\). Empty remainders need no samples.

## 7. Count and proof of the local theorem

Summing squares and ordered cross rectangles gives
\(m(m-1)(k-2)/k\) internal samples. This is an integer under the residue hypothesis. Every size-\(k\) group contributes an integral arm count; at most one group contributes a ceiling. The total arm count is consequently
\(\lceil m(k-1)(d+e)/k\rceil\).

Including the marked points and exterior coordinate products, the total is

\[
\begin{aligned}
r_0
&=m+de+\frac{m(m-1)(k-2)}k
+\left\lceil\frac{m(k-1)(d+e)}k\right\rceil\\
&=ab-\left\lfloor\frac{m(a+b-2)}k\right\rfloor.
\end{aligned}
\]

The second identity uses \(a=m+d,b=m+e\) and integrality of \(m(m-1)(k-2)/k\); it is an exact floor/ceiling identity. The constructions kill every component of the annihilator, so finite-dimensional duality proves surjectivity of (1.1). Padding with zero unmarked products gives any \(r\ge r_0\). The public `HigherPencil.augmented_span_of_annihilator` has exactly this type of implication for the actual derivative and exterior products.

## 8. Common factors and ordinary tangent gluing

Choose \(h\) disjoint marked subsets of \(m\) labels among the \(r\) labels, possible because \(mh\le r\). Assign each remaining label to one of the blocks. For a chosen block, Theorem 1 gives a specialization using its \(m\) marks. If that block also has surplus assigned labels, set their first and second variations to zero when using this witness. Thus the local map still spans.

These separate specializations share the same parameter types, but need not initially share values. Each local tangent matrix has a nonzero maximal minor. The product of the finitely many minors is a nonzero polynomial, so a common complex assignment exists. Place each point's third factor in its assigned coordinate block. First and second variations then affect that block; third variations have independent coordinates in every block. This is the content of the public `CriticalHigher.Blocks.spans_of_blocks`. Reindexing \(\mathrm{Fin}\,h\times\mathrm{Fin}\,k\) as \(\mathrm{Fin}(kh)\) yields Theorem 2. At the ceiling, `CriticalLastSlice.TwoPlanes.generic_rank_of_witness` supplies the original generic-rank conclusion.

## 9. Exact example families and limits of the claim

For \(m=k+1\), one obtains the earlier family

\[
a=k+1,\quad b=1+kt,\quad c=k(k-1)t,\quad
r=(k+1)(k-1)t.
\]

The tangent statement holds for \(k\ge2,t\ge1\). To invoke the displayed ordered generic-rank theorem without permutation, check \(a\le b\le c\) separately; for example \(k=4\) gives
\(5\times(4t+1)\times12t\) of rank \(15t\), for every \(t\ge1\).

A residue example outside the earlier local screens is, for every even \(t\ge4\),

\[
(a,b,c,r)=(7,3t+1,6t-3,14t-7),\qquad
(k,m,h)=(3,7,2t-1).
\]

Here \(mh=r\), \(k(ab-r)=m(a+b-2)\), \(a\le b\le c\), and
\(abc=r(a+b+c-2)\). The source compares this family with three earlier local pencil screens. That comparison is not a novelty claim against all published tensor-rank literature or all current upstream reductions.

Unresolved directions include other residues of \(m\), multiple nontrivial residue groups and their cross rectangles, variable block sizes, and arbitrary critical formats. The theorem does not close all of R3.H3 or the Friedland conjecture.

## 10. Formal verification and submission disposition

The original exact GF(101) audits include 198 allocation cases, 36 local derivative matrices, and 4,999 even-\(t\) arithmetic checks for the residue extension. The \(m=k+1\) predecessor separately checks inner blocks, exterior arms, local derivatives, and common-factor examples. These are finite audits of the formulas, not proofs of the arbitrary-parameter theorem.

The recovered `UniformMarkPerturbation.lean` has now passed a fresh kernel check as part of the [five-module helper unit](../lean_other/README.md). Its verified theorem says that a finite complex polynomial matrix injective at zero is injective at some nonzero parameter. It does **not** itself construct the stacked matrix in §2, identify its derivative value, prove the kernel identity, or prove the restricted tangent theorem. The [immutable verification record](../lean_other/verification/20261201T020925Z/verification.json) and individual axiom audit establish only the listed helper declarations.

The general coordinate decomposition, allocation, perturbation instantiation, and exact R3 reindexing still need full formalization. No `.lean.in` insertion draft is presented as a completed module.

**Official PR disposition.** The unrestricted R3.H3 target has a stronger quantifier than this theorem. No exact eligible child ID for this residue theorem has been verified in the current catalog. This manuscript is ready for mathematical review and subsequent formalization; it is not an `OMA.solution` for a pre-existing stronger target. The repository paper route describes solved problems, so automatic publication under that route is not claimed.

## Sources

- [Residue theorem source](../source/other_math/library_recovered/FRIEDLAND_MARK_RESIDUE.md) and [the \(m=k+1\) predecessor](../source/other_math/library_recovered/FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md), with their exact Python audits and saved results in the same directory.
- Public research commit [42c2dfcbd8e2c46994cea38e1d798b30fda65739](https://github.com/miracleyacchi-lab/open-math-agents/commit/42c2dfcbd8e2c46994cea38e1d798b30fda65739), [recovered Git manifest](../source/other_math/recovered_git/marked_residue/MANIFEST.json). The commit's checkpoint and the fuller saved manuscript are distinguished in that manifest; not every saved file is claimed to have been committed there.
- [R3 source at the manuscript audit baseline](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.lean), read at upstream `6e235ef60c6eda226038e53a43595abe1f8640d2`; public annihilator, common-specialization, block-gluing and generic-rank signatures were checked directly. The later limited final-main comparison concerns the two prepared formal reductions and does not replace this manuscript's separately pinned R3 audit.
- [Completed helper unit and provenance](../lean_other/README.md), [source map](../lean_other/SOURCE_MAP.json), and [complete inventory](../inventory/OTHER_MATH_SUBMISSION_INVENTORY.md).
