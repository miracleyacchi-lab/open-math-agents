# Independent audit of the triangular intercept criterion

Date: 2026-11-30. Auditor: task3, independently of the theorem author
(task1) and the analytic helper author (root).

## Verdict

The paper proof in `TRIANGULAR_INTERCEPT_CRITERION.md` is valid under its
stated additional certificate. No missing implication from the leaf
bound to that certificate is used. The assembled conditional finiteness
theorem remains a paper result using external ESS; the three new Lean
analytic lemmas establish their stated auxiliary results, not the whole
forest theorem.

The mathematical audit checks all Sections 1--8, including the closed
marking corollary. The separate arithmetic examples are diagnostics.
Their prime-chain conditions alone are not substituted for the full two
source identities. There is no missing `TriangularLocalExamples.lean`
dependency: the final note explicitly keeps the splitting example as
paper arithmetic, and no such new Lean file is claimed.

## Logical checks

1. **A finite description really is obtained.** Retaining all branches
   and leaves and at most `R0` extra unary marks gives at most
   `2L0-1+R0` skeleton vertices in a nonempty actual forest. The number
   of top/bottom labels, term counts, and degree vectors is bounded.
   Source colours, segment emptiness, the order of distinct labels, and
   `c in {0,1,2}` add only finitely many patterns. Variable coefficient
   heights cause no problem because each coefficient is a coordinate
   in the same fixed group `G`.

2. **Elimination is acyclic in the required order.** Empty segments have
   their equal `q=z` labels identified. A bottom uses smaller immediate
   child tops. A nonempty top uses its smaller bottom and only the
   smaller labels allowed in its intercept expression. Ordering all
   distinct top and bottom labels, rather than just marked bottoms,
   therefore gives a strict dependency order even for references
   between different branches or forests. Polynomial substitution
   retains every minus sign and never declares ordinary labels to be
   units.

3. **ESS is applied to a genuinely fixed group.** The coordinates lie in
   one `G=<2,5,S>` across the entire pattern. Minimal vanishing blocks
   give nondegenerate equations with `k-1` monomial ratios in
   `G^(k-1)`, whose rank is `(2+|S|)(k-1)`. Coefficients are fixed
   nonzero rationals after choosing the pattern. Singleton blocks are
   impossible. Minimal partitions deal with degeneracy of the expanded
   source equations; no unjustified whole-equation nondegeneracy is
   assumed.

4. **Interpolation preserves the equations for every real time.** Equal
   endpoint ratios force equal exponential slopes within each block.
   Thus each block remains zero for all `t in R`, and both complete
   source equations remain valid. The polynomially defined labels are
   continuous; integer, prime, and valuation properties are not claimed
   for intermediate times.

5. **The positivity argument is not circular.** At a time when all
   retained labels are merely nonnegative, the polynomial intercepts
   are nonnegative because their coefficient coordinates are positive
   and their exponents are nonnegative integers. Positive source
   products make each root positive. The affine equations and child
   product equations then propagate strict positivity downward through
   the finite skeleton. This proves the boundary implication. The
   finite strictly-positive region is consequently both open and
   closed, contains time zero, and equals the real line. Positivity
   outside the nonnegative region was never assumed in this argument.

6. **Triangular rigidity closes the induction.** In the same increasing
   label order, each bottom is one positive exponential monomial minus
   one, hence is constant by positivity on the whole real line. Each
   nonempty top is a positive monomial minus a finite sum of positive
   monomials in already processed labels. Every subtracted term must
   have the leading slope; evaluation at zero makes the remaining
   coefficient positive. Empty tops are already their bottoms. The
   complete root products therefore are monomials, and each source
   equation `C exp(u t)=D exp(v t)+1` forces `u=v=0`.

7. **The conclusion is exactly conditional finiteness.** One ratio
   template determines one exponent pair. Finitely many patterns and
   templates imply finitely many exponent pairs, and actual supports
   are finite in number for a fixed pair because all their primes lie
   below the complete source values. The separately proved support
   uniqueness is stronger than needed. This gives a bound on `K` within
   the certificate class, not within the entire bounded-leaf class.

8. **The marking corollary preserves the hypotheses.** Factorization of
   each resulting positive intercept gives a single monomial in the
   displayed retained prime labels, with its remaining coefficient in
   `G`. Every such prime is below the segment top because
   `prime <= beta < q`. Bounded total multiplicity gives the degree
   bound. The condition is imposed after all marks on every resulting
   segment; no closure or degree bound is inferred from mere membership
   of prime divisors in the full support.

9. **Positive-unit and binary-weight corollaries are valid.** With no
   extra marks and degree zero, a positive intercept expressed as at
   most `T0` positive `G`-units is precisely an allowed intercept
   polynomial. The theorem can always be applied with term cap
   `max(1,T0)`, covering `T0=0` when no positive intercept is present.
   Canonical binary expansion supplies such a representation with
   exactly `wt_2(beta)` summands from `<2,5>`. Thus a fixed leaf cap and
   fixed maximum binary weight admit only finitely many actual
   triples. Zero intercepts have weight zero and require no nonempty
   segment representation.

10. **The boundedness and full-divergence statements have the correct
    quantifiers.** Within actual solution classes with fixed `L0`,
    bounded `K` implies the inherited bound `max(a,e)<=A(L0,K0)`.
    The strict inequality `beta<q<=5^A+1<=2^(3A+1)` implies binary
    length, and hence binary weight, at most `3A+1`. Conversely, a
    fixed weight cap gives a finite class and a bound on `K` by item 9.
    For sequences, fixing an arbitrary weight cap and eventually
    exceeding the corresponding finite maximum `K` proves full
    `K_j -> infinity => W_2(P_j) -> infinity`, not merely subsequence
    unboundedness. The explicit bound for each fixed `K0` proves the
    converse. Applying the same finite-class argument to each fixed
    `G` gives divergence of the maximum positive `G`-unit additive
    length. These are assertions about actual bounded-leaf solution
    classes, not equivalences for arbitrary integers.

11. **Normalization preserves the new additive length.** Because
    `A in G`, multiplying each positive summand by `A` or `A^(-1)`
    proves `ell_G(beta/A)=ell_G(beta)`. Such representations exist for
    the nonnegative integer intercepts by binary expansion and for
    their normalized values by scaling. This does not assert existence
    for every positive rational number. Binary runs generally yield a
    signed expansion; the note correctly makes no bounded-run
    finiteness claim from the positive-sum criterion.

## Lean helper correspondence

`TriangularPositiveCore.lean` was read in full. Its log reports the three
declarations with only `propext`, `Classical.choice`, and `Quot.sound`.
No external Diophantine theorem has been introduced as an axiom.

| Declaration | Checked correspondence |
|---|---|
| `positive_everywhere_of_nonnegative_boundary` | A finite continuous family, initial strict positivity, and the nonnegative-boundary implication imply strict positivity for every real time. The finite hypothesis is present where openness of the intersection is used. |
| `positive_monomial_minus_sum_slopes` | Every finite positive summand is bounded by the full positive sum; the inherited all-real two-monomial lemma forces its slope to equal the leading slope. |
| `positive_monomial_minus_sum_is_monomial` | The previous slope equality, the positive coefficient at zero, and the exact factored exponential identity are all concluded. The empty sum is valid. |

`SourceSupportUniqueness.lean` was also read: it derives membership from
the inherited complete-source reachability equivalence, then uses
extensionality. It does not assume a new source-exponent finiteness
result. The audit did not duplicate root's integrated rebuild; the
recorded source hashes identify the exact reviewed files.

## Remaining mathematical issue

The original unrestricted problem still requires a reason that actual
bounded-leaf solutions admit boundedly many closed marks, bounded term
and degree complexity, and coefficients from a fixed finite-rank group,
or another argument excluding the failure of those conditions. Neither
the new criterion nor the existing local affine identities establish
that assertion.

The primary external input is ESS Theorem 1.1, printed p. 808 in
<https://arxiv.org/pdf/math/0409604>. Its hypothesis is used precisely in
item 3 above. The theorem statement and rank convention were independently
checked during phase 8, and the present audit checks the new reduction
to that same fixed-group theorem.

The additional positive-unit additive-length, binary-weight, and
normalization corollaries were independently checked after the original
main-proof audit. They add no Lean module and do not alter the
formalization boundary above.
