# Independent semantic audit: smooth-leaf uniform tails and prefix mass

Date: 2026-11-30 (JST). Reviewer: separate Task 1 agent.

**Result: accepted.** The six modules `SmoothLeafTail.lean`,
`SmoothGridTail.lean`, `ActualSmoothTail.lean`,
`UniformTailExclusion.lean`, `GrahamPenaltyTail.lean`, and
`SmoothTailModulus.lean` were read in full. Their final uniform tail
and prefix-mass statements apply to the complete support of `ExactData`.
No leaf-count or exception-count bound is hidden in their premises.
The dyadic constants are valid for every natural `m`, including zero.

This is independent semantic source review, not a claim to have rerun
the root's fresh combined build. The recorded source hashes pin the
reviewed versions; the root's compiler logs provide execution evidence.

## 1. Boundary leaves above a cutoff

The lower forest on labels `p<=T` retains every ordinary child of each
retained vertex, because children have smaller labels. Thus its leaves
are exactly the original leaves at most `T`; it does not create spurious
leaves by truncating children.

A leaf of the upper forest `p>T` is either an original leaf or a boundary
vertex all of whose original children lie at most `T`. Choose one such
child for each boundary vertex. It is a root of the lower forest:
another parent in the lower forest would, by unique parenthood, have
to equal the boundary vertex, contradicting their cutoff positions.
The choices are injective, also by unique parenthood. Therefore

\[
\#\{\text{upper boundary leaves}\}
\le\#\{\text{lower roots}\}
\le\#\{\text{original leaves }\le T\}.
\]

This correctly counts roots and leaves of different truncated forests;
it does not assume that the newly created boundary leaves are themselves
original leaves.

The finite weighted-forest estimate from Phase 7 is then applied to
`1/(p-1)`. Actual parent-child scaling gives
`2/(parent-1)<=1/(child-1)`. Every boundary leaf has `p-1>=T`, so its
weight is at most `1/T`. Original large leaves retain their actual
weights. Hence

\[
\sum_{p\in P,\ p>T}\frac1p
\le2\left(\frac{\#\{\ell\le T\}}T+
\sum_{\ell>T}\frac1{\ell-1}\right)
=2\sum_{\ell\text{ leaf}}\min\left(\frac1T,\frac1{\ell-1}\right).
\tag{1}
\]

All sums are finite and every positivity requirement is established.
The equality with the minimum has the correct integer cutoff convention:
for `p<=T` the minimum is `1/T`, and for `p>T` it is `1/(p-1)`.
At `p=T+1` the two weights are equal, which is permitted.

## 2. The smooth exponent grid is an upper bound for actual leaves

Every actual leaf has the full factorization

\[
\ell+1=2^h5^t,\qquad h\ge1,\quad t\ge0.
\]

The pair `(h,t)` is computed from the factorization of `ell+1`.
Distinct leaves have distinct pairs: equal pairs give equal `ell+1`
and hence equal leaves. The reindexing by the image of exponent pairs
therefore uses a proved injection, not an unjustified multiplicity-one
assumption about an arbitrary list.

Since each ordinary leaf satisfies `ell>=3`,

\[
\frac1{\ell-1}\le\frac2{\ell+1}=2\,2^{-h}5^{-t}.
\tag{2}
\]

The larger grid includes values that do not correspond to prime leaves
and even the formal pair `(h,t)=(1,0)` corresponding to `ell=1`.
This only enlarges an upper bound; it is not used as an actual leaf.
All actual-leaf arithmetic is supplied from `ExactData` and the actual
`allForest`, whose node set is the whole `P`.

## 3. Verification of the constants, including m=0

At `T=2^m`, split the finite pair set into a rectangle
`1<=h<=m+1, 0<=t<=m`, a horizontal tail `h>=m+2`, and the remaining
vertical tail `t>=m+1`.

The rectangle has at most `(m+1)^2` pairs, each capped by `2^{-m}`.
The two tails are bounded by finite geometric-sum estimates, then by

\[
2\sum_{h\ge m+2}2^{-h}\sum_{t\ge0}5^{-t}
=\frac54\,2^{-m},
\]

\[
2\sum_{h\ge1}2^{-h}\sum_{t\ge m+1}5^{-t}
=\frac12\,5^{-m}\le\frac12\,2^{-m}.
\]

These displayed infinite-series expressions merely explain the constants;
the Lean implementation proves finite superset bounds with a finite
upper index and discards a nonnegative remainder. It does not invoke an
infinite sum or analytic limit.

Since `5/4+1/2=7/4<=2`, the capped leaf sum is bounded by

\[
\frac{(m+1)^2+2}{2^m}.
\]

For `m=0`, the rectangle has one formal pair, the horizontal constant is
`5/4`, and the vertical constant is `1/2`; the same estimate is valid.
There is no use of `m-1`, a positive-m assumption, or a missing initial
case. The generic geometric lemmas even allow ratio zero and handle
empty finite sets correctly.

Combining with (1) gives precisely

\[
\boxed{\sum_{p\in P,\ p>2^m}\frac1p
\le\frac{2(m+1)^2+4}{2^m}.}
\tag{3}
\]

The existing exact finite product-tail inequality multiplies this bound
by 2, so

\[
\boxed{F(P)-F(P\cap[1,2^m])
\le\frac{4(m+1)^2+8}{2^m}.}
\tag{4}
\]

Both final signatures contain only `E : ExactData a e P` and the natural
cutoff index `m`. Neither `L` nor `K` occurs as a premise or parameter.
The geometric decay therefore holds uniformly over actual solutions
with arbitrarily many leaves or exceptions, if such solutions exist.

## 4. Moving-source gaps and the symmetric large-exponent case

Put `d=product(p : p in P, p<=2^m)`, the positive unreduced denominator
of the actual finite prefix. The previously audited source identities
and uniform rational gap yield

\[
\frac1{4d^2}\le E_m+\frac2{2^a},\qquad
\frac1{4d^2}\le E_m+\frac2{2^e},
\quad E_m=\frac{4(m+1)^2+8}{2^m}.
\tag{5}
\]

The second inequality is justified by the actual five-source error
`2/5^e<=2/2^e`; it is not obtained by silently replacing the base.
That bridge is explicitly proved in the imported Phase 7 source-error
lemma. Both moving-source gaps allow the other exponent to vary without
any boundedness premise.

If `m<=max(a,e)`, then either `m<=a` or `m<=e`. The final proof makes
that case split and uses the corresponding inequality in (5). In either
case its source error is at most `2/2^m`. Thus

\[
\frac1{4d^2}\le\frac{4(m+1)^2+10}{2^m},
\]

which, after multiplication by positive denominators, gives exactly

\[
\boxed{2^m\le\bigl(16(m+1)^2+40\bigr)d^2.}
\tag{6}
\]

The constants 16 and 40 are correct. The condition requires only one
source exponent to reach `m`; it does not accidentally require both.
When `m=0`, (6) reads `1<=56 d^2`, which follows because the unreduced
prefix denominator is positive. Empty prefixes are allowed with `d=1`;
no denominator is zero.

## 5. What these theorems do not assert

The uniform tail and finite-prefix mass are exact necessary conditions
for the whole actual forest. They do not imply that `d` is bounded as
`m` increases, that `L` or `K` is bounded, or that every large source
exponent violates (6). A count-only contradiction to leaf divergence is
not contained in these signatures.

The constants were checked directly against the proof's finite
rectangle/tail decomposition and against the source-gap arithmetic.
No finite numerical experiment is being substituted for an all-m proof.
No hidden premise equivalent to the claimed tail or prefix-mass
conclusion was found.


## 6. Large-child Graham defects

The new local definition is

\[
\delta_p=1-\frac{p+1}{p-1}
\prod_{q\in C(p)}(1-1/q).
\]

`grahamDefect_eq_multiplier_defect` proves on the actual support that
this equals the previous `1-rho_p`, using the complete ordinary
factorization of `p+1`. In particular, the denominator is `p-1`, not
`p+1`, and no selected-child factorization is substituted.

Because the parent correction is at least 1 and the child product is
nonnegative, the finite union bound gives

\[
\delta_p\le1-\prod_{q\in C(p)}(1-1/q)
\le\sum_{q\in C(p)}1/q.
\]

Distinct parents have disjoint child sets by supply uniqueness. For
any collection `J` all of whose children exceed `2^m`, summing and
reindexing by the disjoint union gives

\[
\sum_{p\in J}\delta_p
\le\sum_{q\in P,\ q>2^m}1/q
\le\frac{2(m+1)^2+4}{2^m}.
\tag{7}
\]

The generic theorem permits any subset `J` of `P` and proves an upper
inequality for its signed defects. A leaf has a negative extended
defect; its empty child condition is vacuous. Consequently any statement
calling the left side a sum of *nonnegative internal penalties* must
restrict `J` to internal vertices or branches. This is satisfied when
`J` is all branches whose minimum child exceeds the cutoff. The theorem
itself is valid for the larger generic domain and does not assert
nonnegativity there.

No degree bound or branch-count bound occurs. All children are charged,
and unique parenthood prevents reusing a child in the summed estimate.
Thus the inequality applies to actual branching forests, not merely to
a relaxed model permitting arbitrary prime sets.

## 7. Explicit all-n tail modulus

The final corrected `SmoothTailModulus.lean` and its successful axiom
report were inspected. Its natural-number induction proves

\[
2(2n+9)^2+4\le2^{n+8}\quad(n\ge0).
\]

At zero this is `166<=256`. The induction is justified by the exact
nonnegative polynomial difference

\[
2[2(2n+9)^2+4]-[2(2(n+1)+9)^2+4]
=8n^2+56n+86.
\]

Substituting `m=2n+8` into (3) and (7) and dividing by
`2^(2n+8)` therefore gives the explicit modulus

\[
\sum_{p>2^{2n+8}}1/p\le2^{-n},\qquad
\sum_{p\in J}\delta_p\le2^{-n}
\]

when all children of members of `J` exceed `2^(2n+8)`. The same signed
versus internal-defect scope from Section 6 applies to the second
inequality. Every `n`, including zero, is covered. There is no implicit
limit or unproved eventual-growth assertion in this finite modulus.

The corrected compiler log reports only `propext`, `Classical.choice`,
and `Quot.sound`. An earlier temporary failing development log was
replaced by this successful final log and is not counted as evidence of
acceptance.
