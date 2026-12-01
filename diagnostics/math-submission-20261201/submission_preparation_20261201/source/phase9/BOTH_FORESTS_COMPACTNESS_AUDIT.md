# Independent audit: bounded complexity in both source forests

Date: 2026-11-30.

Reviewed file: research_phase5/BOTH_FORESTS_COMPACTNESS.md.

**Verdict:** the stated conditional theorem is mathematically valid.
I found no missing compactness hypothesis, uncontrolled product limit,
or finite-limit countercase. No finite search is needed for this audit.
The theorem remains a paper proof, not a newly Lean-checked declaration.

## 1. Exact quantifiers and structural scope

The valid statement is
\[
\forall L_0,K_0\in\mathbb N\ \exists A\in\mathbb N\
\forall a,e,P,
\quad
\begin{cases}
a\ge1,\ e\ge1,\\
\operatorname{ExactBalance}(a,e,P),\\
L(P)\le L_0,\\
K(P)\le K_0
\end{cases}
\Longrightarrow a\le A.
\]
Here \(P\) is the full finite support of distinct ordinary primes,
excluding \(2,5\). Its actual child set is all ordinary prime divisors
of \(p+1\), and
\[
M(p)=2^{v_2(p+1)}5^{v_5(p+1)}.
\]
The count \(L\) is over all terminal leaves of \(P=D_2\sqcup D_5\).
The count \(K\) is over all internal vertices of this same union with
\(M(p)\ne2\). It includes both positive five-adic multipliers and
binary reset exponents at least \(2\).

The bounds do not apply only to the five-source forest. They also do
not bound just the number of positive five-adic steps. Either
weakening would leave an unbounded number of binary resets outside
the hypothesis, invalidating the eventual multiplier-2 conclusion.

Arbitrary multiplier sizes, terminal exponents, prime labels, and
lengths of multiplier-2 runs remain allowed. \(A\) can depend on
\(L_0,K_0\); no explicit value or effective computation of \(A\)
is furnished by this proof.

## 2. The full forest and the uniform log tail

Ordinary valuations of exact balance give completeness,
ordinary squarefreeness, unique parents, and
\[
p+1=M(p)\prod_{q\in C(p)}q.
\]
All edges strictly decrease natural-number labels. Every vertex
therefore has a terminal descendant. Unique parentage implies that
the finite forest is covered by at most \(L_0\) full ancestor paths.
These paths can overlap, which is harmless in an upper bound.

On an upward path,
\[
p_{j+1}-1\ge2(p_j-1).
\]
For integer \(B\ge2\), the first vertex \(p_0>B\) on this path
satisfies \(p_0-1\ge B\). Consequently
\[
\sum_{j\ge0}\frac1{p_j}\le
\frac1{p_0-1}\sum_{j\ge0}2^{-j}\le\frac2B.
\]
For any support in the proposed counterexample sequence,
\[
0\le\sum_{\substack{p\in P\\p>B}}\log(1+1/p)
\le\frac{2L_0}{B}. \tag{1}
\]
The integer-cutoff constant \(2L_0/B\) in the paper is valid.
The looser \(2L_0/(B-1)\) from the initial outline would also
suffice. Most importantly, this bounds all large vertices,
including ancestors of fixed small leaves.

## 3. Subsequence selection and local inheritance

Negation of the quantified theorem permits a sequence with
\(a_j\to\infty\) and both structural bounds fixed.

For the natural-number sequence \(e_j\), one can choose a
subsequence on which either one value \(e_*\ge1\) occurs
constantly, or \(e_j\to\infty\). Diagonal extraction over the
countably many ordinary primes then makes each membership
indicator eventually constant. It preserves these exponent
limits.

Each finite cutoff of the resulting support \(P_\infty\)
eventually agrees exactly with the corresponding cutoff of
\(P_j\). Completeness, squarefreeness and unique parentage
pass to the limit because a violation would use finitely
many fixed vertices.

For a fixed prime \(p\), the full child set and the value
\(M(p)\) are determined solely by \(p+1\). Thus the
properties “leaf,” “branching,” and “exceptional internal
vertex” cannot change when a parent escapes to infinity.
Any \(L_0+1\) limiting leaves, or \(K_0+1\) limiting
exceptions, would occur simultaneously in sufficiently
late finite supports. Hence the limits retain both bounds.

This is the needed local argument; it does not assume
that all components, roots, or source labels stabilize.

## 4. Product convergence is justified without losing mass

A completely explicit way to pass (1) to the limit is to fix
\(B<C\). The finite sum over \(P_\infty\cap(B,C]\) stabilizes,
so it is at most \(2L_0/B\). Taking the supremum over \(C\)
gives the same bound for the limiting log tail.

The limiting partial log sums are nonnegative and bounded:
finite products are bounded by \(2\), and each fixed
partial product stabilizes. Therefore the infinite product
\[
F(P_\infty)=\exp\!\sum_{p\in P_\infty}\log(1+1/p)
\]
exists. For fixed \(B\) the small-prime parts stabilize, while
both omitted tails are bounded by \(2L_0/B\).
First choose \(B\) and then a sufficiently late \(j\);
this proves
\[
F(P_j)\longrightarrow F(P_\infty).
\]

Thus large leaves, very large resets, or whole components
escaping to infinity cannot carry a missing positive amount
of the abundance product under the uniform leaf bound.

## 5. Every finite limiting support is excluded

The unchanged full balance gives
\[
F(P_j)=\frac2{(1+2^{-a_j})(1+5^{-e_j})}.
\]
The two exponent cases are both covered.

If \(e_j\to\infty\), the limiting product equals \(2\).
A finite support with at least two odd primes would give
\(\prod(p+1)=2\prod p\), whose left side is divisible by
\(4\) while its right side has two-adic valuation \(1\).
A singleton would require \(p=1\), and the empty support
would require \(1=2\).

If \(e_j=e_*\ge1\), a finite limiting support would give
\[
(5^{e_*}+1)\prod_{p\in P_\infty}(p+1)
=2\cdot5^{e_*}\prod_{p\in P_\infty}p.
\]
For nonempty support, the left side is divisible by \(4\)
and the right side has two-adic valuation \(1\). For empty
support, the equality gives \(5^{e_*}=1\), contrary to
\(e_*\ge1\).

This is an elementary parity argument for the entire
limiting product. It neither invokes a theorem that fixed
\(e\) bounds \(a\), nor assumes that an unbounded sequence
of labels automatically leaves an infinite support.
The full union \(D_2\sqcup D_5\) is essential to this
particular limit equation.

## 6. Infinite support produces an eventual multiplier-2 ray

Every retained vertex has a terminal descendant because
natural labels decrease strictly along child edges.
The limiting support is therefore covered by the
ancestor paths of its at most \(L_0\) leaves.
Since the support is infinite, one of these finitely
many paths is infinite upward.

The case \(L_0=0\) is already impossible at this point:
a nonempty support has a terminal descendant. Otherwise
\(L_0\ge1\).

The branch count is also finite. For each finite
upper-label truncation, all children of every retained
vertex remain in the truncation. No new terminal leaves
are created. The finite-forest identity therefore bounds
its branching vertices by \(L_0-1\) whenever it is
nonempty. An arbitrary finite collection of limiting
branch vertices fits inside one such truncation, proving
the same global bound.

There are at most \(K_0\) exceptional internal vertices.
An infinite increasing path visits each of these finitely
many exceptional or branching vertices at most once.
After them, every parent on the path has one child and
smooth multiplier exactly \(2\):
\[
q_{j+1}+1=2q_j.
\]
Internal vertices with \(M=2\) but more than one child
are correctly handled by the separate branch count.
Terminal leaves need no multiplier bound.

## 7. The prime-ray contradiction

For the resulting infinite tail,
\[
q_j=2^j(q_0-1)+1.
\]
The starting vertex \(q_0\) is an odd prime, so Fermat
gives \(2^{q_0-1}\equiv1\pmod{q_0}\). Hence
\[
q_0\mid q_{q_0-1},\qquad q_{q_0-1}>q_0.
\]
This contradicts the primality of that later vertex.
All paths considered are actual retained prime vertices,
not integer-only or composite-allowed models.

The contradiction proves the existence of \(A(L_0,K_0)\).
There is no need for an S-unit theorem, irrationality of
an individual ray product, or multiplicative independence
between several ray products.

## 8. Relation to earlier ray research

The proof reuses real earlier ingredients:

- research_previous/multiple_rays.md, Section 7, already
  gives bounded-leaf reciprocal tails, diagonal support
  limits, and the possibility of multiple infinite rays.
- PR45's pure-dyadic-root and Cunningham-chain work already
  gives modular obstructions to a multiplier-2 prime run.
- PR46 explicitly warns that large labels and large reset
  multipliers can escape while a finite local support
  remains. Section 5 of the new proof resolves that case
  using the full balance rather than assuming it away.
- PR47–PR49 retain pure dyadic rays with varying binary
  exponents. Their hypotheses do not uniformly bound
  the number of binary resets.

The additional hypothesis here is a uniform count of
all internal multipliers different from \(2\), on both
source forests. Fixed five-adic budget does not imply
this hypothesis: arbitrarily many pure binary resets
could still occur.

The result also differs from the separate five-source
fixed-exception S-unit theorem. That theorem concerns
a particular complete residual chain and bounds \(e\)
for a fixed exception count. The present theorem bounds
\(a\) directly, but assumes bounded structural complexity
of the full support.

These comparisons justify treating the theorem as a
new assembly within the present research, not claiming
that its tail estimates or prime-chain obstruction are
new, and not making a literature-wide priority claim.

## 9. Precise remaining consequence and limitation

A useful contrapositive is:

> Along any sequence of actual solutions with
> \(a_j\to\infty\), the quantity \(L(P_j)+K(P_j)\)
> must tend to infinity.

Indeed, if \(L+K\le C\), then both counts are at most
\(C\), so the theorem bounds \(a\) by \(A(C,C)\).
If the leaf count is uniformly bounded, this further
forces \(K(P_j)\to\infty\).

This does not show that either count is uniformly
bounded for H2. The existing weight and reciprocal-loss
budgets allow these counts to grow. It also does not
give an explicit relation between \(a\) and \(L+K\).

The valid conclusion is a conditional absolute bound,
with a complete paper proof and no numerical search.
The unconditional H2 remains open. Only previously
identified forest infrastructure, not this compactness
theorem as a whole, is currently claimed Lean-checked.
