# An explicit finite bound for both source exponents

Date: 2026-11-30. Parent research commit:
`4e083ca04741753b332511a8abee0e0e41d2d3cf`.
This replaces the existence proof M09 by an elementary finite construction.

**Continuation update:** the entire theorem is now proved from actual `ExactData`
in `ExactExplicitBound.lean`, and from the original integer n in
`UpstreamExplicitBound.lean`. The original paper proof below is retained.
The full fresh-build record is `verification.json`; the independent semantic
audit is `FINITE_BOUND_SEMANTIC_AUDIT.md`.
It retains the hypotheses bounding both structural parameters.

## 1. Definitions and exact theorem

Let `ExactData a e P` have the same meaning as in `BalanceCore.lean`
and the preceding integration. Thus `P` is a finite set of ordinary primes
(primes different from 2 and 5), and

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

Assume \(a,e\ge1\). The complete ordinary-prime forest is the disjoint
union of the actual binary and five-source forests. Its children are
the ordinary prime divisors of \(p+1\). The proved unique-supply property
makes different parents' child sets disjoint, and the ordinary part of
every \(p+1\) is squarefree. Consequently

\[
p+1=M(p)\prod_{q\in C(p)}q,\qquad
M(p)=2^{v_2(p+1)}5^{v_5(p+1)}\ge2.
\]

Let \(L\) count the leaves of the complete forest. Let \(K\) count
the **internal** vertices with \(M(p)\ne2\), including such vertices
when they also branch. Fix natural \(L_0,K_0\), and assume
\(L\le L_0\) and \(K\le K_0\).

Define the following natural numbers and functions:

\[
\begin{aligned}
N&=2L_0+K_0,\\
C(H)&=H\,2^H,\\
D(x)&=x^x,\\
U(H)&=64(L_0+1)D(C(H))^2,\\
H_0&=2,\qquad H_{i+1}=U(H_i),\\
A(L_0,K_0)&=2C(H_N)^2+4.
\end{aligned}\tag{1}
\]

**Theorem.** Under precisely these assumptions,

\[
\boxed{\max(a,e)\le A(L_0,K_0).}\tag{2}
\]

No upper bound on \(e\), a multiplier, a prime label, or a pure-chain
length is an input to (1). The bound is primitive recursive and very
large. For example \(H_1=2^{54}(L_0+1)\); numerical practicality is
not asserted. The formula uses exactly \(N\) recurrence steps to
compute \(H_N\), while its proof uses the \(N+1\) intervals through
\((H_N,H_{N+1}]\).

The result holds under (E) and the two positive-exponent hypotheses;
it does not require the additional congruence restrictions of H2.
It does **not** prove bounds for \(L\) or \(K\) in H2.

## 2. Structural vertices and a finite chain obstruction

Call a vertex critical if it is a leaf, branches, or is internal with
\(M(p)\ne2\). Every other vertex has exactly one child \(q\) and
satisfies \(p+1=2q\).

Write \(r\) for the number of roots and \(B\) for the number of
branching vertices. Counting edges gives

\[
\sum_{p\text{ internal}}(|C(p)|-1)=L-r,
\qquad B\le L-r.
\]

Hence the number of critical vertices is at most
\(L+B+K\le2L+K\le N\). This loose bound also covers an empty
forest, so no positivity of \(L_0\) is hidden here.

A pure upward segment beginning at an odd prime \(q\) has

\[
q_j=2^j(q-1)+1.
\]

Fermat's theorem makes \(q_{q-1}\) divisible by \(q\), while
\(q_{q-1}>q\). Therefore a segment whose vertices are all prime has
at most \(q-2\) edges. If \(q\le H\), its last vertex satisfies

\[
q_j\le 2^H(H-1)+1\le H2^H=C(H).\tag{3}
\]

This is a finite statement: primality and the recurrence are needed
only on the segment. `FiniteCunninghamSegments.lean` formalizes the
closed form, length bound and (3), using the previous checked
`CunninghamRayObstruction.lean` arithmetic.

**Empty-interval lemma.** If there is no critical vertex in
\((H,U(H)]\), then

\[
P\cap(C(H),U(H)]=\varnothing.\tag{4}
\]

Indeed, from any vertex at most \(U(H)\), follow its unique child
while it is noncritical. Strict descent in the natural numbers ends
at a critical vertex \(q\). The hypothesis forces \(q\le H\).
Reversing the finite descent and applying (3) bounds the starting
vertex by \(C(H)\). There is no infinite-ray extraction in this step.

## 3. A rational gap independent of the moving source

The key elementary lemma is the following:

> For natural \(u,d,m\), if \(d>0\) and
> \(u/d<2m/(m+1)\), then
> \[
> \frac{2m}{m+1}-\frac ud\ge\frac1{4d^2}.\tag{5}
> \]

No reduced-fraction assumption or bound on \(m\) is required.
Since \(u/d<2\), the positive integer \(2d-u\) is at least 1.
If \(m+1\ge4d\),

\[
\frac{2m}{m+1}-\frac ud
=2-\frac ud-\frac2{m+1}
\ge\frac1d-\frac1{2d}
=\frac1{2d}\ge\frac1{4d^2}.
\]

If \(m+1<4d\), the integer numerator
\(2md-u(m+1)\) is at least 1, so the gap is at least
\(1/[d(m+1)]>1/(4d^2)\). These two cases cover all \(m\).

`UniformAbundanceGap.lean` proves (5) over the rationals, both from
the integer cross-product inequality and from the strict fractional
inequality. The same checked theorem applies to \(m=5^e\) and
\(m=2^a\).

Set

\[
F(S)=\prod_{p\in S}\frac{p+1}{p},\quad
\Theta_e=\frac{2\cdot5^e}{5^e+1},\quad
\Theta_a=\frac{2\cdot2^a}{2^a+1}.
\]

Equation (E) says

\[
(1+2^{-a})F(P)=\Theta_e<2,
\qquad (1+5^{-e})F(P)=\Theta_a<2.\tag{6}
\]

For every \(S\subseteq P\), we thus have
\(F(S)\le F(P)<\min(\Theta_e,\Theta_a)\). Write
\(F(S)=u/d\) using the unreduced denominator \(d=\prod_{p\in S}p\).
If every element of \(S\) is at most an integer \(C\ge1\),

\[
d\le C^{|S|}\le C^C=D(C).
\]

Using (5) for each source gives the two uniform gaps

\[
\Theta_e-F(S)\ge\frac1{4D(C)^2},\qquad
\Theta_a-F(S)\ge\frac1{4D(C)^2}.\tag{7}
\]

This uniformity is what avoids a circular bound on the other exponent.

## 4. A finite tail estimate from the leaf count

Every vertex belongs to the ancestor path of some leaf. At every edge,

\[
p+1\ge2q\quad\Longrightarrow\quad p-1\ge2(q-1).
\]

On any such path, let \(q_0\) be its first vertex above an integer
cutoff \(T\ge2\). Then \(q_0-1\ge T\), and the next ancestors
satisfy \(q_j-1\ge2^jT\). For a path with \(m+1\) such vertices,

\[
\sum_{j=0}^{m}\frac1{q_j}
\le\frac1T\sum_{j=0}^{m}2^{-j}<\frac2T.
\]

Only the finite geometric sum is used. Covering by at most \(L_0\)
leaf paths, allowing repeated vertices in the upper estimate, proves

\[
\sum_{p\in P,\ p>T}\frac1p\le\frac{2L_0}{T}.\tag{8}
\]

Let \(S=P\cap[1,T]\). The finite inequality
\(1-\prod_i(1-x_i)\le\sum_i x_i\), for \(0\le x_i\le1\),
and \(F(P)<2\) give

\[
\begin{aligned}
F(P)-F(S)
&=F(P)\left(1-\prod_{p\in P\setminus S}\frac p{p+1}\right)\\
&\le2\sum_{p\in P\setminus S}\frac1{p+1}
\le2\sum_{p\in P\setminus S}\frac1p
\le\frac{4L_0}{T}.\tag{9}
\end{aligned}
\]

No analytic convergence or infinite product is required for (8) or (9).

## 5. A large exponent forces a critical vertex in a prescribed interval

Fix \(H\ge2\), and suppose \((H,U(H)]\) contains no critical
vertex. By (4), the prefixes through \(C=C(H)\) and \(U=U(H)\)
are the same set \(S\). Equations (6), (7), and (9) imply

\[
\frac1{4D(C)^2}
\le\Theta_e-F(S)
=F(P)-F(S)+2^{-a}F(P)
\le\frac{4L_0}{U}+2^{1-a}.\tag{10}
\]

The definition of \(U\) gives

\[
\frac{4L_0}{U}<\frac1{16D(C)^2}.
\]

Also \(C\le2^C\), hence \(D(C)=C^C\le2^{C^2}\). If
\(a\ge2C^2+5\), then

\[
2^{1-a}\le\frac1{16\cdot2^{2C^2}}
\le\frac1{16D(C)^2}.
\]

Thus the right side of (10) is less than \(1/(8D(C)^2)\),
contradicting its left side. We have proved

\[
a\ge2C(H)^2+5
\quad\Longrightarrow\quad
\text{a critical vertex lies in }(H,U(H)].\tag{11}
\]

For the other exponent, use the second identity in (6):

\[
\frac1{4D(C)^2}
\le\Theta_a-F(S)
=F(P)-F(S)+5^{-e}F(P)
\le\frac{4L_0}{U}+2^{1-e}.
\]

The same proof gives (11) with \(e\) in place of \(a\).

## 6. Finite iteration finishes the bound

For \(H\ge2\), \(U(H)>C(H)\ge H\), and \(C\) is increasing.
The intervals \((H_i,H_{i+1}]\), \(0\le i\le N\), are therefore
pairwise disjoint. If \(a>A(L_0,K_0)\), then for each such \(i\),

\[
a\ge2C(H_N)^2+5\ge2C(H_i)^2+5.
\]

By (11), every one of these \(N+1\) intervals contains a critical
vertex. That contradicts the bound of \(N\) critical vertices.
Thus \(a\le A\). Repeating the identical finite argument with
\(e>A\) proves \(e\le A\), hence (2).

No compactness, subsequence, limiting support, S-unit theorem, or
ineffective existence constant occurs in this construction.

## 7. Completed Lean integration

The theorem (2) is now fully checked, including the actual source and
forest interfaces. No S-unit result or compactness theorem is an axiom.

| Layer | Checked source |
|---|---|
| Exact actual support and original integer normalization | Frozen `BalanceCore.lean`, `UnitaryNormalization.lean` |
| Actual complete forest, internal M != 2 exceptions, critical count | `ExactForestCutoff.lean` |
| Finite pure segments and empty critical intervals | `FiniteCunninghamSegments.lean`, `ExactForestCutoff.lean` |
| Uniform rational gap and actual prefix denominator bound | `UniformAbundanceGap.lean`, `ExactAbundanceGap.lean` |
| Finite reciprocal tail from the actual leaf count | `ForestReciprocalTail.lean` |
| Finite abundance-product tail and both source errors | `ExactProductTail.lean` |
| Exact cutoff numerics and finite recurrence | `FiniteCutoffNumerics.lean`, `FiniteThresholdRecurrence.lean` |
| Large exponent forces critical interval; final bound | `ExactExplicitBound.lean` |
| Original n, actual leaves and actual internal exceptions | `UpstreamExplicitBound.lean` |

The principal checked statement is

```lean
theorem explicit_max_bound (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    max a e ≤ exponentCap L0 K0
```

The positive-exponent formulation is also a theorem. The formal derivation
in fact needs no positivity premise beyond `ExactData`; this strengthens
the domain without removing the two structural bounds. The exact original
integer-level statement is in `upstream_bounded_complexity_exponents`.

The full source gate, fresh dependency rebuild, exact source hashes, and
standard-axiom reports are recorded in `verification.json`. The inherited
phase6 audit is retained as `PRIOR_PHASE6_EXPLICIT_BOUND_INDEPENDENT_AUDIT.md`;
its earlier unformalized status is superseded by the present complete proof.

## 8. Relation to the remaining problem

For every fixed pair \((L_0,K_0)\), (1) is now an actual formula,
not just the name of an unknown threshold. Equivalently, for any
solution with \(\max(a,e)>A(L_0,K_0)\), at least one of
\(L>L_0\) or \(K>K_0\) holds.

However, no uniform \(L_0,K_0\) for all H2 solutions has been proved.
The formula alone does not eliminate solutions with increasing
structural complexity. `SEGMENT_AUDIT.md` and
`MULTI_CHILD_GRAHAM.md` analyze those two remaining directions.

## Sources and provenance

- The exact support and normalization definitions are included in
  `BalanceCore.lean`, `ExactFiveForest.lean` and `UnitaryNormalization.lean` from the
  accepted parent package; the forest interface is `ForestCore.lean`.
- The earlier nonconstructive theorem is
  [parent BOTH_FORESTS_COMPACTNESS.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/BOTH_FORESTS_COMPACTNESS.md).
- `CunninghamRayObstruction.lean` supplies the earlier finite composite
  term; its present finite-segment use does not require an infinite ray.
- The rational gap, recurrence and two-exponent conclusion are new in
  this phase. The proof above is self-contained given the established
  actual-forest properties; it uses no external analytic-number-theory
  finiteness theorem.
