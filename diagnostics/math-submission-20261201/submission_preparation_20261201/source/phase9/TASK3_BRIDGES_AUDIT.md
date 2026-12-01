# Task 3: actual-forest bridges for the explicit exponent bound

Date: 2026-11-30 (JST). Prior mathematical and formalization package:
`erdos1052_explicit_complexity_bound_20261130`, whose original parent is
`4e083ca04741753b332511a8abee0e0e41d2d3cf`.

## What was inherited and checked

The preceding package already proved on paper

\[
\max(a,e)\le A(L_0,K_0),\quad
A=2C(H_N)^2+4,\quad N=2L_0+K_0,
\]

where \(C(H)=H2^H\), \(D(C)=C^C\),
\(H_0=2\), and \(H_{i+1}=64(L_0+1)D(C(H_i))^2\).
Its Lean files covered the finite prime-segment obstruction and the
uniform rational-gap arithmetic, but did not yet connect all finite
forest and source estimates into the global theorem.

The two-exponent uniformity is valid: for each actual prime prefix
\(S\subseteq P\), both moving source targets lie strictly above
\(F(S)\), and the gap lemma is uniform in the natural-number source
parameter. Neither an upper bound on \(e\) nor a split between bounded
and unbounded \(e\) is used.

## 1. ExactForestCutoff.lean

This file constructs `ExactData.allForest` directly from `ExactData a e P`:
its nodes are exactly `P`, and its children at `p` are the ordinary prime
divisors of `p+1`. The previous exact-balance theorems supply closure,
strict descent, and uniqueness of parents.

The new definitions are:

* `smoothMultiplier p = 2^((p+1).factorization 2) * 5^((p+1).factorization 5)`;
* `internalExceptions`: internal vertices with multiplier different from two;
* `Ktotal`: the cardinality of this exact internal-exception set;
* `criticalVertices`: leaves, branching vertices, and internal exceptions.

`criticalVertices_card_le` proves
\(\#\operatorname{criticalVertices}\le2L+K\), with `Ltotal` equal to the
existing full two-source leaf count. Branching vertices use the correct
upper bound \(B+r\le L\), proved from the excess-child identity. No
lower bound \(B\ge L-r\) is assumed.

`noncritical_pure_step` proves from actual successor factorization that
every noncritical vertex satisfies \(p+1=2q\) for a child \(q\in P\).
Strong induction on the natural vertex label constructs a *finite*
prime segment from a critical vertex up to every vertex. Applying the
checked finite Cunningham-segment endpoint theorem then proves

\[
\bigl(\operatorname{criticalVertices}\cap(H,U]=\varnothing\bigr)
\Longrightarrow P\cap(H2^H,U]=\varnothing.
\]

The checked wrapper `prime_prefix_eq_of_empty_critical_interval`
states the equality of the finite prefixes at \(U\) and \(H2^H\)
when \(H2^H\le U\). No limit, subsequence, unbounded ray, or prior
prime-height cutoff appears in the proof.

## 2. ExactAbundanceGap.lean

Define

\[
F(S)=\frac{\prod_{p\in S}(p+1)}{\prod_{p\in S}p},
\qquad \Theta_b(j)=\frac{2b^j}{b^j+1}.
\]

The file proves directly from the natural-number exact balance equation

\[
(1+2^{-a})F(P)=\Theta_5(e),\qquad
(1+5^{-e})F(P)=\Theta_2(a).
\]

It proves positivity, monotonicity under subsets, and \(F(P)<2\).
For every \(S\subseteq P\), with unreduced denominator
\(d=\prod_{p\in S}p\), it connects the prior uniform rational-gap
theorem to both actual source targets:

\[
\frac1{4d^2}\le\Theta_5(e)-F(S),\qquad
\frac1{4d^2}\le\Theta_2(a)-F(S).
\]

The two declarations `bounded_subset_uniform_five_gap` and
`bounded_subset_uniform_two_gap` additionally derive, rather than assume,
\(d\le C^C\) whenever \(C\ge1\) and every element of \(S\) is at most
\(C\). Their conclusions use the explicit uniform lower bound
\(1/[4(C^C)^2]\).

The identities and gap theorems actually hold for all natural exponents
for which `ExactData` holds. The positive-exponent hypotheses in the
paper theorem therefore cause no missing boundary case.

## 3. ForestReciprocalTail.lean

This supplies a finite-sum proof of the tail estimate, strengthening the
formalization beyond a path-cover argument.

For a natural-label forest \(F\), let \(G\) be the induced forest of
labels strictly greater than a cutoff \(T\). Because child labels
strictly decrease, every root of \(G\) was already a root of \(F\).
The child count at each remaining vertex only decreases. The identity
\(L=r+\sum_{\text{internal }p}(\#C(p)-1)\) therefore proves
\(L(G)\le L(F)\).

Choose one child of each internal vertex of \(G\). Uniqueness of parents
makes this choice injective. For any nonnegative weight satisfying
\(2w(p)\le w(q)\) along every edge, finite summation yields

\[
2\sum_{p\text{ internal}}w(p)\le\sum_{p\in G}w(p),
\qquad \sum_{p\in G}w(p)\le2\sum_{\ell\text{ leaf}}w(\ell).
\]

For the actual prime forest, `child_doubling_scale` proves
\(2(q-1)\le p-1\) from the exact even and ordinary-prime divisibility
of \(p+1\). Apply the weight theorem with \(w(p)=1/(p-1)\).
Since every tail leaf satisfies \(p-1\ge T\), the actual-data wrapper
`reciprocal_tail_le_of_leaves_le` proves

\[
\sum_{p\in P,\ p>T}\frac1p\le\frac{2L_0}{T}
\quad (T>0,\ L\le L_0).
\]

This proof uses only finite sets, finite sums, rational arithmetic, and
the already proved exact forest structure.

## 4. UpstreamExplicitBound.lean and independent assembly review

The parent integration supplied the declaration
`Erdos1052Phase3.ExactData.explicit_max_bound`. Its only inputs beyond
`ExactData` are `Ltotal <= L0` and `Ktotal <= K0`, and it proves
`max a e <= exponentCap L0 K0`.

The parent files `ExactExplicitBound.lean`, `ExactProductTail.lean`,
`FiniteCutoffNumerics.lean`, and `FiniteThresholdRecurrence.lean` were read
in full for an independent semantic review. The numerical contradiction
uses a lower bound four times larger than one gap fraction, while the
tail and source errors together are smaller than two such fractions.
The finite counting argument requires one actual critical vertex in
each of N+1 disjoint intervals. All actual-forest, product-tail,
source-gap, and interval-forcing premises are discharged in the final
`explicit_max_bound`; none is inserted as a hypothesis into that theorem.

The additional file `UpstreamExplicitBound.lean` defines
`actualInternalExceptions n` directly from the original integer n.
It proves equality with the normalized exact-data exception set. The
unchanged previous `UnitaryNormalization.exactData` theorem then gives
the checked declaration

\[
\begin{gathered}
\operatorname{IsUnitaryPerfect}(n),\quad
\forall p:\ (p\text{ prime}\land p\ne2\land p^2\mid n)\iff p=5,\\
\#\operatorname{actualLeaves}(n)\le L_0,\qquad
\#\operatorname{actualInternalExceptions}(n)\le K_0\\
\Longrightarrow\quad
\max(v_2(n),v_5(n))\le A(L_0,K_0).
\end{gathered}
\]

The separate dyadic bound and effective escape alternative are also
checked. Leaves are excluded from `actualInternalExceptions`, matching
the paper definition exactly. The original H2's structural bounds
remain additional explicit hypotheses; no such bounds are inferred.

## Verification

All four new files compiled with exit status zero under Lean 4.33.1 and
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Their twenty-four explicit
axiom audit reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. Source scans found no proof holes or new axioms.

The development build reused the previously verified `.olean` files of
the inherited forty-file package. It did not claim a new full rebuild of
those dependencies. The parent integration can perform a fresh complete
build after combining these files with its new finite product-tail,
cutoff arithmetic, and finite recurrence theorems.

These files close the actual-forest and actual-source estimates needed
by that assembly. They do **not** prove that the original H2 has bounded
leaf count or bounded internal-exception count, and they do not by
themselves constitute an official submission of H2.
