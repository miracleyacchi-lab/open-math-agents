# Independent audit: quantitative fixed-support solution count

**Verdict: accepted as a paper cardinality theorem, conditional on the
stated common intercept-support and leaf-cap hypotheses.** No exponent
height bound or solution count over varying support groups follows from
it. This audit reviews `QUANTITATIVE_FIXED_SUPPORT_COUNT.md` and the
four support-uniqueness lemmas in `SourceSupportUniqueness.lean`; it
introduces no additional Lean theorem or external axiom.

## 1. Skeleton and polynomial counts

For a nonempty actual forest, the inherited identity
`L=R+sum_branches(degree-1)` gives
`n=L+B<=2L0-1`. The proposed `N=2L0` is a safe overestimate. Every
actual skeleton can be temporarily labelled with `1,...,n` and encoded
by one parent map with an extra value 0 for roots. Allowing invalid
maps, source colours on all vertices, and all zero/nonzero segment
patterns only enlarges the class. Therefore

\[
3\sum_{n=1}^N[4(n+1)]^n\le3N[4(N+1)]^N
\]

is valid. The factor 3 is justified by the inherited source cap
`c=v5(2^a+1) in {0,1,2}`, applied with the stated positive binary
exponent. Neither prime labels nor multiplier exponents are being
mistakenly counted as discrete shapes.

Before collecting terms, the leaf expression is
`A W-A-beta` and has at most 3 nonzero monomial occurrences. A branch
expression is `A M product(q_child)-A-beta` and has at most the product
of the child counts plus 2. Substituting `A=1,beta=0` for a zero segment
can only reduce the count. With disjoint child subtrees,
`n_v=1+sum n_child`, so induction gives

\[
t_v\le3^{n_v-1}+2\le3^{n_v}.
\]

The source equation takes the product of the root expressions of one
colour and then adds `-X-1` or `-Y-1`. Its root subtrees contain at most
`N` retained vertices in total. Thus **each** source equation has at
most `T=3^N+2` raw nonzero terms. Equal monomials, numerical coincidences,
or structural cancellations do not invalidate this upper bound.

## 2. Partitions, block counts, and the correct ESS rank

Minimal vanishing blocks exist for every actual zero sum. Every raw
term is nonzero at a positive point, so no block has size one. A block
with `k` terms gives `k-1` monomial-ratio variables after fixing its
reference index. Minimality gives the required nondegeneracy; it is
not being assumed for the full expanded source equation.

For one **fixed** ordinary-prime set `S`, the positive rational group
`G=<2,5,S>` has rank `d=2+|S|`. The ratio vector is in
`G^(k-1)`, whose rank is **`d(k-1)`**, not merely `d`. The proposed
bound uses exactly that rank.

The external input was checked directly against Evertse, Schlickewei,
and Schmidt, *Linear equations in variables which lie in a
multiplicative group*, Annals of Mathematics 155 (2002), Theorem 1.1,
printed page 808. Its nondegenerate solution-count bound is
`exp((6n)^(3n)(r+1))`; the direct-product rank multiplication is also
explicitly discussed on printed page 810. Taking `n=k-1` and
`r=d(k-1)` gives the displayed bound in the audited note. The case
`k=2` has at most one possible ratio and causes no exceptional case.

Primary source: <https://arxiv.org/pdf/math/0409604>.

The simplification to

\[
U=3^{(6T)^{3T}(dT+1)}
\]

is safe because `k-1<=T` and `exp(1)<3`. The coefficients are fixed
nonzero rationals within a pattern, and the ESS bound is uniform in
those coefficients. Positive intercepts are coordinates in the fixed
group; zero intercepts have already been substituted out.

A partition of `m` labelled terms is encoded injectively by assigning
each label the least label in its block, hence at most `m^m` choices.
The pair of source partitions has at most `T^(2T)` choices. There are
at most `2T` terms across both equations, and each block has at least
two terms, so the total number of blocks is at most `T`. Consequently
the ratio-template count is at most `T^(2T) U^T`. No extra product over
individual variables or unbounded unary lengths is missing.

## 3. Passing from templates to triples

The inherited phase8 proof fixes both complete source equations along
the full real multiplicative interpolation of two points in a common
template. Root positivity, then downward positivity, holds for all real
times. The bottom-up monomial-rigidity argument therefore fixes both
source coordinates `X,Y`. The argument does not presume that the
interpolated coordinates remain integers or prime labels. Hence one
nonempty actual template supplies at most one exponent pair `(a,e)`.

The new Lean lemmas make the last counting step exact: full source
reachability is independent of the proposed support `P`, and the
already proved partition `D2 union D5=P` gives

\[
p\in P\iff\operatorname{SourceReach}(a,p)
                  \lor\operatorname{FiveReach}(e,p).
\]

Two actual supports with the same exponents are therefore equal. The
four lemmas in `SourceSupportUniqueness.lean` follow directly from this
partition and the reachability definitions; their printed reports use
only the standard three axioms. Thus each template gives at most one
actual triple, even if internal polynomial coordinates were not fixed
by the interpolation argument.

Multiplication yields exactly

\[
3N[4(N+1)]^N T^{2T}
3^{T(6T)^{3T}(dT+1)}.
\]

## 4. Scope and a wording refinement

The count is uniform over choices of a **fixed** support set having
the given cardinality. It does not bound the union over all support
sets of that cardinality. A bound on the rank generated by each
individual solution also does not provide a single group for all
solutions. The audited note states both distinctions correctly.

The integer above bounds cardinality, not the largest exponent or an
enumeration stopping point. The note's phrase “the largest `a` or `e`
is not bounded by (1)” should preferably read “the largest `a` or `e`
is **not shown to be** bounded by (1)”. The proof establishes no height
comparison; it also does not produce a counterexample to a coincidental
comparison with that very large number. This is a wording refinement,
not a mathematical defect in the cardinality theorem.

The source-closure uniqueness is Lean checked. The skeleton counting,
minimal-block enumeration, ESS use, inherited full interpolation
argument, and assembled numerical count remain paper proofs, exactly
as the audited note states.
