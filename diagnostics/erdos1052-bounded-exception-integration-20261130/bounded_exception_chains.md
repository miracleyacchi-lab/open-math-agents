# Full-source unary chains with boundedly many exceptional steps

2026-11-30. Phase 5. Status: paper proof using an explicitly cited
S-unit finiteness theorem; the external finiteness theorem is not asserted
to have been formalized in the local Lean development.

## 1. Scope and conclusion

The shared ledger `ledger_start.md` was read before this investigation.
Its original H2 target, cutoff \(e\ge41\), complete sources, and exact
balance remain unchanged. The earlier discussion
`research_previous/multiple_rays.md`, Section 8, correctly says that
bounded leaf count alone does not bound the number of S-unit terms.
The result below isolates a stronger structural hypothesis under which
that obstruction can be removed and nondegeneracy can actually be proved.

Fix a positive integer \(b\), and put

\[
B=5^b,\qquad D=B+1.
\]

Consider a finite unary chain with root \(Q\), whose internal relations
and terminal relation are

\[
q_i+1=M_i q_{i+1},\qquad M_i=2^{h_i}5^{t_i},
\quad h_i\ge1,\quad t_i\ge0,
\tag{1}
\]

\[
q_{\mathrm{leaf}}+1=L=2^r5^u\ge4,
\qquad r\ge1,\quad u\ge0.
\tag{2}
\]

An **exceptional internal step** means \(M_i\ne2\); equivalently,
\((h_i,t_i)\ne(1,0)\). Such a multiplier is at least 4. The terminal
step is not counted as exceptional, and its five-adic exponent is
unrestricted. Let \(K\) be the number of exceptional internal steps.

Impose the exact complete quotient equation

\[
\boxed{DQ=5^e+1.}\tag{3}
\]

> **Theorem.** For each fixed \(b\ge1\) and each fixed \(K\ge0\),
> there are only finitely many tuples consisting of \(e\) and a chain
> satisfying (1)--(3) with exactly \(K\) exceptional internal steps.
> There is no a priori bound on the ordinary run lengths, the exceptional
> multipliers, or the terminal exponents \(r,u\).

The theorem even permits composite odd vertices; requiring every vertex
to be an ordinary prime only makes the class smaller. In particular it
applies to the genuine residual component when

\[
e=bp,\qquad b\in\{1,2,4\},\qquad p>1\text{ odd},\qquad
Q=\frac{5^{bp}+1}{5^b+1}.
\tag{4}
\]

Primality of \(p\) is not needed for this finiteness statement. In the
actual two-leaf case it is supplied by the previously proved divisor
packet reduction.

Taking a finite union over \(b\in\{1,2,4\}\) and \(K\le K_0\) gives
a bound \(e\le E(K_0)\) for this structural class. **No numerical value
of \(E(K_0)\) is provided by the argument below.** The cited theorem
gives a bound on the number of solutions, not on their heights.

This is not a proof of \(L_5\ge3\), not a uniform bound on \(K\), and
not a bound on \(a\) even when \(e\) belongs to a finite set. The
general fixed-\(e\) problem remains outside this conclusion.

## 2. The exact signed expansion

Every chain with \(K\) exceptional internal steps has positive integers

\[
w_0,w_1,\ldots,w_{2K+1}
\]

with all the following properties:

\[
\boxed{
Q-1=\sum_{j=0}^{2K+1}(-1)^{j+1}w_j,
\qquad 2w_j\le w_{j+1},
\qquad w_j\ge2.
}\tag{5}
\]

Each \(w_j\) is a product of powers of 2 and 5. The number of terms
depends on the number of exceptional steps, not on the full chain
length.

Here is an induction from the leaf upward. At the leaf the list is

\[
[2,L],\qquad q_{\mathrm{leaf}}-1=-2+L.
\]

The doubling condition holds because \(L\ge4\). If a parent has
multiplier 2, then

\[
q_{\mathrm{parent}}-1=2(q_{\mathrm{child}}-1),
\]

so multiply every entry of the list by 2; no terms are added. For an
exceptional multiplier \(M\ge4\), the exact recurrence is

\[
q_{\mathrm{parent}}-1
=M(q_{\mathrm{child}}-1)+M-2.
\tag{6}
\]

Replace the old list \([w_0,w_1,\ldots]\) by

\[
[2,M,Mw_0,Mw_1,\ldots].
\tag{7}
\]

Its alternating signs still give (6). The first two new comparisons
are \(4\le M\) and \(2M\le Mw_0\); the rest are inherited.
Smoothness is preserved. Each exceptional step adds exactly two terms,
proving (5).

This induction is valid for mixed chains as well as pure dyadic chains.
It does not discard the additive defect \(M-2\) at a reset.

## 3. Why no subset of these signed monomials can cancel

The doubling inequalities imply

\[
\sum_{i<j}w_i<w_j\qquad\text{for every }j.
\tag{8}
\]

For \(j=0\), this is \(0<w_0\). If it holds at \(j\), then

\[
\sum_{i<j+1}w_i
<2w_j\le w_{j+1},
\]

which proves the induction.

For any nonempty subset of the indices, choose its largest index \(j\).
Regardless of the choices of signs, the magnitude of its \(w_j\) term
exceeds the sum of the magnitudes of all the other selected terms.
Consequently every nonempty signed subsum is nonzero.

This is stronger than asserting that the complete alternating sum is
positive. The S-unit theorem needs nonvanishing of *all* nonempty
subsums, and (8) supplies exactly that requirement.

## 4. The complete source makes the S-unit equation nondegenerate

Substitute (5) into (3):

\[
5^e-5^b=D\sum_{j=0}^{2K+1}(-1)^{j+1}w_j.
\tag{9}
\]

Dividing by the fixed nonzero integer \(5^b\) gives

\[
\boxed{
5^{e-b}+\frac{D}{5^b}
\sum_{j=0}^{2K+1}(-1)^j w_j=1.
}\tag{10}
\]

Every vertex is at least 3, since the leaf is \(L-1\ge3\) and the
upward recurrence increases it. Hence \(DQ\ge3D>D\), so (3) implies
\(5^e>5^b\) and \(e>b\). The first coordinate in (10) is therefore
an ordinary positive integer power of 5; no truncated natural-number
subtraction or negative-exponent convention is needed.

Consider a purported vanishing nonempty subsum of the left-hand side.

- If it omits the \(5^{e-b}\) term, the common nonzero coefficient
  \(D/5^b\) can be canceled, contradicting Section 3.
- If it includes that term, multiplication by \(5^b\) would imply
  \(D\mid5^e\). But \(D=5^b+1\) is even and \(5^e\) is odd.

Thus every solution furnished by a chain is nondegenerate. This is
where the full equation \(DQ=5^e+1\) is used. A merely selected prime
divisor of the source does not provide (9).

## 5. Application of the finite-rank unit-equation theorem

Set

\[
n=2K+3,
\qquad
\Gamma=\langle5\rangle\times\langle2,5\rangle^{2K+2}
\subset(\mathbb Q^*)^n.
\tag{11}
\]

The first coordinate is \(5^{e-b}\), and the others are the \(w_j\).
The rank of this direct-product group is

\[
\boxed{r_\Gamma=1+2(2K+2)=4K+5.}\tag{12}
\]

In particular, it is **not** rank 2: the different tuple coordinates
vary independently. The coefficients of (10) are fixed when \(b,K\)
are fixed.

Evertse--Schlickewei--Schmidt, Theorem 1.1, bounds the number of
nondegenerate solutions of a fixed linear equation in a finite-rank
multiplicative group. In its notation the bound is

\[
A(n,r)\le\exp\bigl((6n)^{3n}(r+1)\bigr).
\tag{13}
\]

Apply it over \(\mathbb C\) to the subgroup (11); all our coordinates
are rational. Sections 3--4 establish the required nondegeneracy.
Therefore the vectors in (10) form a finite set. In particular only
finitely many \(e\) occur.

The primary source is J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt,
*Linear equations in variables which lie in a multiplicative group*,
Annals of Mathematics **155** (2002), 807--836, Theorem 1.1:

- https://annals.math.princeton.edu/2002/155-3/p04
- https://arxiv.org/pdf/math/0409604 (Theorem 1.1 on printed page 808).

The direct application gives at most
\(\exp((6(2K+3))^{3(2K+3)}(4K+6))\) vectors for each fixed \(b,K\).
This is a **cardinality bound**, not a bound on the largest exponent.

## 6. The vector determines the whole compressed chain

Write the chain from root to leaf as

\[
2^{[m_0]},M_1,2^{[m_1]},M_2,\ldots,M_K,2^{[m_K]},L,
\tag{14}
\]

where \(2^{[m]}\) denotes a run of \(m\) internal multipliers equal to
2, each \(M_i\ne2\), and \(L\) is the terminal smooth value. All
\(m_i\ge0\). This is notation for a sequence of steps, not a product
of the displayed symbols.

The entries of (5) recover these quantities exactly:

\[
\begin{aligned}
w_0&=2^{m_0+1},\\
M_{i+1}&=\frac{2w_{2i+1}}{w_{2i}}
&& (0\le i<K),\\
2^{m_{i+1}+1}&=\frac{w_{2i+2}}{w_{2i+1}}
&& (0\le i<K),\\
L&=\frac{2w_{2K+1}}{w_{2K}}.
\end{aligned}
\tag{15}
\]

The induction in Section 2 or direct multiplication of the successive
prefix multipliers proves these identities. Unique factorization
recovers every \((h_i,t_i)\) and \((r,u)\) from the smooth values.
The vertices are then recovered from the terminal value by (1).
Thus finiteness of the vectors gives finiteness of the entire chain
tuples, not only of a projection of them.

## 7. The one-reset pure formula as a special case

For a pure chain with exactly one reset, let its top run have length
\(m\), the reset exponent be \(h\ge2\), its bottom run have length
\(k\), and its leaf be \(2^r-1\), \(r\ge2\). Then

\[
Q-1=2^{A_3}-2^{A_2}+2^{A_1}-2^{A_0},
\tag{16}
\]

where

\[
A_3=m+h+k+r,\quad A_2=m+h+k+1,\quad
A_1=m+h,\quad A_0=m+1,\qquad A_3>A_2>A_1>A_0.
\]

All four terms are distinct powers of 2, so their nonvanishing subsums
can also be checked by binary uniqueness. The group rank improves to
5 in this pure one-reset case, with five variables including the
5-power. The result still gives finiteness, not emptiness or a numerical
height bound.

The mixed proof is stronger: it permits a positive terminal five-adic
exponent and arbitrary exceptional internal multipliers. It is not a
classification with \(e\) held fixed.

## 8. Relation to the compulsory first reset and the remaining gap

The Phase 4 pure-tail arithmetic obstruction now has a Phase 5 Lean
theorem taking the complete quotient equation as its premise. To apply
it when \(K=0\) in the present, potentially mixed family, one additional
elementary bridge is needed. A chain with no exceptional internal step
has

\[
Q-1=2^m(2^r5^u-2).
\]

For the residual (4), the complete source gives \(Q\equiv1\pmod5\).
If \(u\ge1\), the right side is \(-2^{m+1}\pmod5\), a contradiction.
Thus \(u=0\), and \(L\ge4\) implies \(r\ge2\). Consequently
\(Q-1=2^{m+1}(2^{r-1}-1)\), exactly the form excluded by the pure-tail
theorem. This proves \(K\ge1\) for \(b\in\{1,2,4\}\) and odd
\(p>1\), even though terminal five-adic cost was initially allowed.

The separate Phase 4 paper proof identifies the first exceptional
step as a pure reset at depth

\[
m=\log_2 b+v_2(p-1).
\]

That location statement and the complete graph-to-chain interfaces
are not claimed to have been formalized by the quotient theorem.

The new theorem says that an unbounded family of source exponents in
the genuine two-leaf case cannot have bounded \(K\). For every fixed
\(K_0\), only finitely many exponents occur among such chains with
\(K\le K_0\). Long multiplier-2 runs, very large reset exponents, or
a large terminal five-adic exponent cannot by themselves evade this
conclusion while \(K\) stays bounded.

This leaves a specific possibility: the number of exceptional internal
steps increases without bound. The two-leaf condition does not itself
bound that number. As a combinatorial or composite-allowed integer
chain, a unary chain may have arbitrarily many exceptional steps while
still having one terminal leaf. This does not assert the existence of
such an unbounded family of ordinary-prime chains satisfying (3).

Moreover counting resets alone does not provide an accumulated positive
loss. At a step \(q+1=Mz\), the exact loss is

\[
\delta=\frac{M-2}{q-1}.
\]

It can be small at a large vertex. A proof closing the residual must
therefore supply an additional invariant: for example a uniform upper
bound on \(K\) in actual solutions, or a height-dependent lower bound
on the accumulated reset/mixed losses that contradicts the actual
two-source budgets. Neither invariant is proved here.

Even a bound on \(K\), together with the present theorem, would only
bound \(e\) and its complete five-source chain. The subsequent passage
from finitely many \(e\) to an absolute bound on \(a\) is a further
unresolved step. This distinction is retained in the shared ledger.

## 9. Verification and status

`bounded_exception_check.py` verifies the signed expansion, adjacent
doubling, strict prefix domination, and recovery of all run lengths and
smooth multipliers on a specified finite set of integer chains. It also
checks concrete complete-quotient integer examples. The examples allow
composite vertices and are explicitly not presented as H2 solutions or
collision-free prime forests.

These checks are exact algebra controls. They neither prove the
external S-unit theorem nor replace the all-parameter inductions above.
The overall finiteness result is **M**, with the cited theorem as its
external mathematical input. The separate checked file
`DoublingSignedSums.lean` proves strict prefix domination and arbitrary
nonempty signed-subsum nonvanishing, with only `propext`,
`Classical.choice`, and `Quot.sound`. The chain expansion, recovery
interface, and application of the external S-unit theorem remain paper
proofs; the formal nonvanishing lemma does not silently formalize them.
