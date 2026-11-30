# Bounded structural complexity gives a conditional absolute bound on a

2026-11-30. Phase 5 conceptual follow-up. Status: complete paper proof
under the explicit additional structural bounds below. No numerical
bound is computed, and no unconditional bound on those structural
parameters is claimed.

## 1. Exact statement

Let \(P\) be a finite set of distinct ordinary primes, where ordinary
means different from 2 and 5. Let \(a,e\ge1\) satisfy the unchanged
exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\tag{E}
\]

For each \(p\in P\), define its actual ordinary children and smooth
multiplier by

\[
C(p)=\{q:\ q\text{ ordinary prime},\ q\mid p+1\},
\qquad M(p)=2^{v_2(p+1)}5^{v_5(p+1)}.
\]

Ordinary-prime valuations in (E) give the actual complete forest:
all children belong to \(P\), each occurs once in \(p+1\), each has at
most one parent, and

\[
p+1=M(p)\prod_{q\in C(p)}q.
\tag{1}
\]

This is the union of the two complete source forests, not a selected
subforest. Put

\[
L(P)=\#\{p\in P:C(p)=\varnothing\},
\]

\[
K(P)=\#\{p\in P:C(p)\ne\varnothing,\ M(p)\ne2\}.
\tag{2}
\]

Thus \(K\) counts all internal vertices with a positive five-adic cost
or a binary multiplier exponent at least 2. Branching vertices with
\(M(p)=2\) need not be counted in \(K\); the leaf bound will control
their number. Leaves are counted in \(L\), not in \(K\).

> **Conditional absolute-bound theorem.** For every pair of natural
> numbers \(L_0,K_0\), there exists a natural number \(A(L_0,K_0)\)
> such that every solution of (E) with \(a,e\ge1\),
> \(L(P)\le L_0\), and \(K(P)\le K_0\) satisfies
> \(a\le A(L_0,K_0)\).

The statement allows \(e\), every multiplier exponent, every ordinary
prime, and every unary multiplier-2 run length to vary. It applies in
particular under the original H2 hypotheses, with \(e\ge41\), but
does not require the H2 residue exclusions.

This gives a direct conditional bound on the desired exponent \(a\).
It does not pass through a claim that bounded \(e\) alone bounds \(a\).
The two extra bounds in (2) have not been proved uniformly for H2.

## 2. Reused results and the new assembly

The forest construction and its actual interpretation are already
checked in the Phase 3 files `BalanceCore.lean`, `ExactBinaryForest.lean`,
and `ExactFiveForest.lean`.

The uniform reciprocal tail and diagonal prime-support limit used below
already occur in `research_previous/multiple_rays.md`, Section 7.
They are reproved here so the additional hypothesis and conclusion can
be checked directly. That earlier note did not bound the number of
resets; it correctly retained the possibility of multiple infinite
eventually dyadic rays.

The new assembly adds a bound on the number of exceptional internal
vertices. It then excludes every possible infinite limiting ray by the
elementary finite-length obstruction for multiplier-2 prime chains.
No S-unit theorem is needed for this argument.

PR46's local-limit examples also remain relevant: a very large reset
can escape to infinity while leaving a finite collection of small
vertices. It would be invalid to infer an infinite limiting prime ray
from large labels alone. Section 5 below first rules out a finite
limiting support using the **full exact balance**, and only then
extracts a ray. This is the necessary extra argument.

No claim of novelty in the broader literature is made. The theorem
records an additional conclusion from the audited ingredients in this
research, with its structural hypotheses stated explicitly.

## 3. A uniform product tail from the actual leaf bound

Each node lies on the ancestor path of at least one terminal leaf.
Because each child has at most one parent, the whole finite forest is
covered by at most \(L(P)\) such paths. Paths may overlap; this only
increases the upper estimate below.

For a parent \(p\) and child \(q\), (1) implies

\[
p\ge2q-1.
\tag{3}
\]

On one ancestor path, take its first vertex \(q_0>B\), if one exists.
The subsequent vertices obey

\[
q_j\ge2^j(q_0-1)+1.
\]

For integer \(B\ge2\), \(q_0-1\ge B\), and hence

\[
\sum_j\frac1{q_j}
\le\frac1{q_0-1}\sum_{j\ge0}2^{-j}
\le\frac2B.
\]

Writing \(F(S)=\prod_{p\in S}(1+1/p)\), we obtain

\[
\boxed{
0\le\log F(P\cap(B,\infty))
\le\sum_{\substack{p\in P\\p>B}}\frac1p
\le\frac{2L_0}{B}.
}\tag{4}
\]

This controls large **vertices**, including ancestors of small leaves.
It is not a bound only on components whose leaves are large.

## 4. Diagonal support and passage of local properties

Suppose the theorem were false. Choose solutions
\((a_j,e_j,P_j)\) with \(a_j\to\infty\),
\(L(P_j)\le L_0\), and \(K(P_j)\le K_0\).
After passing to a subsequence, either \(e_j=e_*\ge1\) is constant
or \(e_j\to\infty\).

A further diagonal subsequence makes membership of every ordinary
prime eventually constant. Let \(P_\infty\) be the set of primes whose
eventual membership is true. For every fixed cutoff \(B\), the finite
supports \(P_j\cap[1,B]\) then equal \(P_\infty\cap[1,B]\) for all
sufficiently large \(j\).

The following are local finite properties and pass to this limit:

- complete ordinary-child closure;
- the exact factorization (1) at each retained node;
- at most one parent for any child;
- at most \(L_0\) terminal leaves;
- at most \(K_0\) exceptional internal vertices.

For example, \(L_0+1\) retained terminal leaves would all occur together
in some sufficiently late \(P_j\), contradicting its leaf bound.
Whether a fixed prime is terminal, branching, or has \(M(p)\ne2\)
depends only on the fixed integer \(p+1\), so there is no ambiguity
from parents that escape to infinity.

Equation (4) supplies uniform control beyond each cutoff. Consequently
the infinite product over \(P_\infty\) converges, and

\[
F(P_j)\longrightarrow F(P_\infty).
\tag{5}
\]

For a direct justification, finite partial products stabilize, and
both their omitted log tails are bounded by \(2L_0/B\). First choose
\(B\) large, and then choose \(j\) large. This proves (5) without
interchanging an uncontrolled infinite product and a limit.

The limit's own tail bound follows before any infinite-graph argument:
for fixed \(B<C\), stabilize membership on \((B,C]\) and inherit
the upper bound \(2L_0/B\) from (4). Taking the supremum over \(C\)
gives the same bound for the full limiting log tail.

## 5. The limiting support cannot be finite

The actual balance gives

\[
F(P_j)=\frac{2}{(1+2^{-a_j})(1+5^{-e_j})}.
\tag{6}
\]

If \(e_j\to\infty\), (5)--(6) give

\[
F(P_\infty)=2.
\tag{7}
\]

A finite product over distinct odd primes cannot equal 2. If it has at
least two factors, the equality
\(\prod(p+1)=2\prod p\) has a left side divisible by 4 and a right
side of two-adic valuation 1. With one factor it would give \(p=1\),
and with no factors it would give \(1=2\). Thus (7) forces
\(P_\infty\) to be infinite.

If instead \(e_j=e_*\ge1\), the limit equation is

\[
(5^{e_*}+1)\prod_{p\in P_\infty}(p+1)
=2\cdot5^{e_*}\prod_{p\in P_\infty}p
\tag{8}
\]

when \(P_\infty\) is finite. If that set is nonempty, the left side
is divisible by 4, while the right side has two-adic valuation 1. If
it is empty, (8) gives \(5^{e_*}=1\), contradicting \(e_*\ge1\).
This is precisely the elementary impossibility of an odd unitary-perfect
number. Hence the support is infinite in this case as well.

The requirement \(e\ge1\) is retained explicitly; it is not replaced
by a limit in which a required prime-power factor is silently omitted.

## 6. An infinite support with bounded complexity has an eventual multiplier-2 ray

Every node of \(P_\infty\) descends to a terminal leaf: at each edge
the positive integer label strictly decreases. Its ancestry is unique
because each child has at most one parent. Thus every node lies on the
ancestor path of one of the at most \(L_0\) leaves.

In particular, the support is covered by finitely many ancestor paths.
Since it is infinite, at least one such path is infinite in the upward
direction.

Equivalently, a component with a root labelled \(r\) contains only
descendants with labels at most \(r\), so it is finite. An infinite
component has no root; its unique-parent relation therefore supplies
an infinite upward path. There is no appeal to compactness of the set
of possible parent multipliers in this step.

There are only finitely many branching vertices. To see this with no
assumption about infinite graph cardinality identities, truncate at
label \(B\). The retained set is downward closed because children have
smaller labels, so no new terminal leaves are introduced by this
truncation. The ordinary finite-forest identity gives

\[
\#\{\text{branching vertices with label}\le B\}
\le L_0-1
\tag{9}
\]

whenever the truncated forest is nonempty. Any finite collection of
branching vertices is contained in a large enough truncation; hence
there are at most \(L_0-1\) in the full limit.

There are also at most \(K_0\) exceptional internal vertices, by
Section 4. Past these finitely many vertices, the infinite ancestor
path is unary and has \(M(p)=2\). Therefore it contains an infinite
tail of ordinary primes

\[
q_{j+1}=2q_j-1\qquad(j\ge0).
\tag{10}
\]

This conclusion uses both structural bounds. A leaf bound alone does
not prevent infinitely many resets on an infinite ray.

## 7. Fermat's theorem excludes that prime ray

The exact solution of (10) is

\[
q_j=2^j(q_0-1)+1.
\]

Since \(q_0\) is an odd prime, Fermat's theorem gives
\(2^{q_0-1}\equiv1\pmod{q_0}\). Hence

\[
q_{q_0-1}\equiv0\pmod{q_0},
\qquad q_{q_0-1}>q_0.
\]

This vertex is composite, contradicting the fact that every retained
vertex is an ordinary prime. The assumed unbounded sequence of \(a_j\)
therefore does not exist. A bounded subset of the natural numbers has
a natural upper bound, proving the theorem in Section 1.

## 8. Meaning of the remaining structural hypothesis

If every unary multiplier-2 vertex is contracted, the remaining finite
forest has at most

\[
L(P)+\#\{\text{branching vertices}\}+K(P)
\le2L(P)+K(P)-1
\]

vertices when the forest is nonempty. Overlap between branching and
exceptional vertices only improves the bound. Thus the theorem applies
to uniformly bounded compressed structural size, while the contracted
run lengths and all arithmetic labels are unrestricted.

Equivalently, one may count the vertices that are **not** unary
multiplier-2 vertices, including terminal leaves. A uniform bound on
that intrinsic count bounds both \(L(P)\) and \(K(P)\), so it implies
the conditional absolute bound as well.

The proof does not establish such a count bound for H2. The current
leaf-capacity inequality permits leaf counts growing with \(a\), and
the existing valuation budget permits growing numbers of exceptional
vertices. Therefore the theorem is a rigorous sufficient structural
condition, not a closure of the original conjecture.

This result is distinct from the fixed-\(K\) five-source S-unit theorem.
That theorem bounds \(e\) within a residual one-component class. The
present theorem works directly with both full source forests and bounds
\(a\), but requires uniform structural bounds on their union. No
unproved transfer from bounded \(e\) to bounded \(a\) is used.

## 9. Verification status and references within the research

This note is **M**, not a Lean theorem. Its proof uses the exact forest
properties already supplied by (E), elementary diagonal compactness,
the explicit geometric tail (4), and Fermat's theorem. No finite search
is used, and no S-unit nondegeneracy assertion for a branching forest
is assumed.

The last prime-ray obstruction is independently kernel-checked in
`CunninghamRayObstruction.lean`, including the recurrence's closed form
and `no_infinite_odd_prime_multiplier_two_ray`. Its axiom audit contains
only `propext`, `Classical.choice`, and `Quot.sound`. This verifies
Section 7's elementary arithmetic step; it does not formalize the
compactness, product-limit, or global conditional-bound argument.

Relevant prior files checked during this review:

- `research_previous/multiple_rays.md`, Sections 7--8: bounded-leaf
  product limits, infinite rays, and the earlier S-unit applicability gap.
- `research_single_solution/pr_snapshots/pr45_ERDOS1052_PURE_DYADIC_ROOTS_AND_CUNNINGHAM_OBSTRUCTIONS_20261129.md`,
  Sections 3--4: multiplier-2 runs and modular prime-chain obstructions.
- `research_single_solution/pr_snapshots/pr46_ERDOS1052_COMPONENT_CONCENTRATION_AND_ESCAPE_20261129.md`,
  especially the finite-limit warning in Section 5.
- `research_phase3/ExactFiveForest.lean`: the actual union of the two
  source forests and the exact leaf partition.

The elementary argument has been independently reviewed by the root
agent. No broader claim of original-problem resolution or external
checker acceptance is made.
