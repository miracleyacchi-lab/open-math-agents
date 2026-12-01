# Exact catalogue of useful recovered Lean results

This catalogue identifies submission units by their actual namespaces, theorem
statements, and remaining hypotheses. It covers **100 selected theorems in 40
source files** from the recovered 66-module Erdős 1052 development. The companion
[JSON](OLD_LEAN_THEOREM_CATALOGUE.json) preserves each exact source signature,
fully qualified name, inherited variable declarations, imports, SHA256, historical
compile result, and available individual axiom report.

## Verification status

Every one of the **66 source SHA256 values** matches the unchanged historical
[verification manifest](../source/phase9/verification.json). That record reports
66 successful fresh module checks, 295 axiom reports, and 293 distinct audited
declarations under Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Of the 100 selected declarations below,
94 have an individual report in that historical manifest; the other six occur
in successfully compiled modules. These 66 modules were not rebuilt during
catalogue extraction. No recovered source was edited.

The original standalone five-adic source module was additionally recompiled
now, together with its original nine-theorem audit, using all of
`-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.
Both passed; its original SHA256 is unchanged. See the separate
[fresh verification](../verification/five_source_recheck/20261201T021851Z/verification.json)
and [reproduction instructions](../verification/five_source_recheck/README.md).
Local checks do not imply official acceptance of a submitted PR.

The [catalogue extractor](build_old_lean_catalogue.py) checks all 66 hashes and
regenerates the JSON without compiling Lean or modifying the source tree.

## Common definitions and exact hypothesis boundary

In namespace `Erdos1052Phase3`, `Ordinary p` means
`p.Prime ∧ p ≠ 2 ∧ p ≠ 5`. For natural `a,e` and `P : Finset ℕ`,
`ExactData a e P` has precisely two fields: every member of `P` is ordinary,
and the exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\]

The actual children of `p` are `ordinaryFactors (p+1)`: prime factors after
erasing 2 and 5. The actual binary and five-source reachable sets `D2,D5`
partition `P`. `L2,L5,Ltotal` count their actual leaves, with
`Ltotal=L2+L5`. The smooth multiplier is
`2^((p+1).factorization 2) * 5^((p+1).factorization 5)`.
`Ktotal` counts actual **non-leaves** whose smooth multiplier differs from 2;
leaves are excluded even when their multiplier is not 2. These are definitions
of the actual support, not freely chosen auxiliary forests.
Sources: [BalanceCore](../source/phase9/BalanceCore.lean),
[ExactBinaryForest](../source/phase9/ExactBinaryForest.lean),
[ExactFiveForest](../source/phase9/ExactFiveForest.lean),
[ExactForestCutoff](../source/phase9/ExactForestCutoff.lean).

For the integer-level wrappers, the exact common assumptions are

```lean
hn : Erdos1052.IsUnitaryPerfect n
hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5
```

The second says precisely that 5 is the unique repeated odd prime. It also
includes its existence. The normalization constructs
`ExactData (n.factorization 2) (n.factorization 5) (ordinaryFactors n)` from
those assumptions. The copied upstream definitions match the recorded
FormalConjectures revision; an unfinished conjecture is not imported as a
proved lemma. Sources: [UpstreamDefinitions](../source/phase9/UpstreamDefinitions.lean)
and [UnitaryNormalization](../source/phase9/UnitaryNormalization.lean).

In sections stating only a theorem's final identifier, the full namespace is
given immediately above it. The JSON always records the fully qualified name.

## 1. Absolute five-adic cap on the binary source

Namespace `Erdos1052Phase3.BinarySource`, source
[SourceFiveCap.lean](../source/phase9/SourceFiveCap.lean):

| Theorem | Assumptions and conclusion |
|---|---|
| `not_125_dvd_source` | For any `F : BinarySource a`, `¬ 125 ∣ 2^a+1`. |
| `five_source_exponent_le_two` | For the same source forest, its source exponent `F.c ≤ 2`. |

`BinarySource a` includes a decreasing prime forest with unique parenthood,
`2^a+1=5^c*∏ roots`, and exact node equations
`p+1=2^(h p)*5^(t p)*∏ children`, with `h p>0`. It does not include the entire
two-source unitary balance. Thus this source-only formulation is useful on
its own. See [BinarySource.lean](../source/phase9/BinarySource.lean).

Namespace `Erdos1052FiveSourceBound`, source
[FiveSourceBound.lean](../source/phase9/FiveSourceBound.lean), provides the
balance-level forms `not_dvd_125_of_balance`,
`source_factorization_five_le_two`, and `source_padicValNat_five_le_two`.
Their only premises are that members of the finite `P` are prime and that the
exact balance holds. Positivity of `a` and explicit exclusions of 2 and 5
are unnecessary for these stronger formulations. The key
`source_41_101_collision` rules out simultaneous source divisors 41 and 101.
This bounds `v₅(2^a+1)`, not `a` or `e`.

## 2. Complete classification with at most two binary leaves

Namespace `Erdos1052Phase3.BinarySource`:

| Theorem | Exact scope |
|---|---|
| `two_leaf_classification` | `0<a`, `F : BinarySource a`, and `F.leaves.card≤2` imply `a=1 ∨ a=2 ∨ a=6 ∨ a=10`. |
| `exists_two_leaf_source_iff` | For `0<a`, existence of such a source forest is equivalent to that four-value disjunction. |

The converse includes explicit source-forest witnesses, with leaf sets `{3}`,
`∅`, `{7}`, and `{3,7}` respectively. These witnesses concern the binary
source structure, not existence of unitary-perfect integers for every listed
exponent. Sources: [TwoLeafClassification](../source/phase9/TwoLeafClassification.lean)
and [BinarySourceWitnesses](../source/phase9/BinarySourceWitnesses.lean).

## 3. Lower bounds for the actual forests

Namespace `Erdos1052Phase3.ExactData`; each row also assumes `E : ExactData a e P`:

| Theorem | Further hypotheses | Conclusion |
|---|---|---|
| `three_le_binary_leaves` | `0<a`, `2≤e`, `¬8∣e` | `3≤E.L2` |
| `two_le_five_leaves` | `5≤e`, `¬8∣e` | `2≤E.L5` |
| `total_leaves_eq_binary_add_five` | None | `E.Ltotal=E.L2+E.L5` |
| `five_le_total_leaves` | `0<a`, `5≤e`, `¬8∣e` | `5≤E.Ltotal` |
| `fourteen_le_binary_exponent` | `0<a`, `2≤e`, `¬8∣e` | `14≤a` |

The `H2_...` variants retain the stronger hypothesis `41≤e`. Under `hn,hr`
from the common definitions, `41≤n.factorization 5`, and
`¬8∣n.factorization 5`, namespace `Erdos1052Phase3.UnitaryNormalization`
has `upstream_H2_three_le_binary_leaves`,
`upstream_H2_two_le_five_leaves`, and `upstream_H2_five_le_total_leaves`
for the actual leaf sets defined directly from `n`.
`Erdos1052Phase4.SmallBinaryLowerBound.upstream_H2_fourteen_le_binary_exponent`
gives `14≤padicValNat 2 n` under the same hypotheses.
Sources: [H2BinaryLeaves](../source/phase9/H2BinaryLeaves.lean),
[ExactFiveForest](../source/phase9/ExactFiveForest.lean),
[SmallBinaryLowerBound](../source/phase9/SmallBinaryLowerBound.lean), and
[UnitaryNormalization](../source/phase9/UnitaryNormalization.lean).

## 4. Odd-part divisor count forces five-source leaves

Namespace `Erdos1052Phase3.ExactData`, with `E : ExactData a e P`:

`odd_divisor_count_le_five_roots` and
`odd_divisor_count_le_five_leaves` assume `0<b`, `Odd v`, and `e=b*v` and prove

\[
\tau(v)\le \#\operatorname{roots}(D_5),\qquad \tau(v)\le L_5.
\]

The `odd_part_divisor_count_le_five_roots` and
`odd_part_divisor_count_le_five_leaves` variants use `e=2^s*v` with no
restriction on `s`. In particular these divisor-count inequalities do not
require `¬8∣e`. `three_add_odd_part_divisor_count_le_total_leaves` additionally
assumes `0<a`, `2≤e`, and `¬8∣e`, and proves `3+τ(v)≤Ltotal`.

`prime_odd_part_of_five_leaves_le_two` says that if additionally `L5≤2`
and `1<v`, then `v` is prime. A composite odd part gives `L5≥3`; with the
preceding binary hypotheses, `six_le_total_leaves_of_composite_odd_part`
gives `Ltotal≥6`. These are structural lower bounds; they do not show that
every large odd exponent has many divisors. Sources:
[FiveDivisorCount](../source/phase9/FiveDivisorCount.lean) and
[FiveLeafResidual](../source/phase9/FiveLeafResidual.lean).

## 5. Complete five-source quotients cannot be purely multiplier two

Namespace `Erdos1052Phase5.PureFiveChain`:

`no_pure_equation` rules out

\[
2^h(5^b+1)(2^R-1)=5^b(5^N-1)
\]

when `b=1 ∨ b=2 ∨ b=4`, `Even N`, and `0<N`. This final theorem no longer
assumes separate valuation identities as external premises.
`no_complete_quotient_pure_tail` assumes the same alternatives for `b`,
`Odd p`, `1<p`, and the **complete quotient** identity
`Q*(5^b+1)=5^(b*p)+1`, and proves `Q−1 ≠ 2^h*(2^R−1)` for every `h,R`.
Neither `p` nor `Q` needs to be prime for this arithmetic statement.

For the actual forest, `actual_complete_quotient_has_non_two_edge` adds
`E : ExactData a e P`, `e=b*p`, and `Ordinary Q`, and concludes

```lean
∃ q, E.fiveForest.Desc Q q ∧
  ∃ z ∈ E.fiveForest.children q, q+1 ≠ 2*z
```

Thus a purely unary multiplier-two description of that component is impossible.
The displayed conclusion can also arise from branching, so it does not by
itself assert `Ktotal≥1`. The statement concerns the full quotient as an ordinary prime root; it does
not apply unchanged to an arbitrary prime factor chosen from a composite
quotient. The weaker `actual_complete_quotient_not_pure` and the general
`pure_component_normal_form` are also catalogued. Sources:
[CompletePureFiveObstruction](../source/phase9/CompletePureFiveObstruction.lean),
[CompleteQuotientPureObstruction](../source/phase9/CompleteQuotientPureObstruction.lean),
[PureForestQuotientObstruction](../source/phase9/PureForestQuotientObstruction.lean),
and [MultiplierTwoSourceObstruction](../source/phase9/MultiplierTwoSourceObstruction.lean).

## 6. Fully finite explicit complexity bound

Namespace `Erdos1052Phase6.FiniteCunningham`:
`finite_prime_segment_length_le` assumes primality of every `f i` for `i≤m`,
`f 0≠2`, and `f(i+1)+1=2*f i` for `i<m`, and proves `m≤f 0−2`.
`finite_prime_segment_endpoint_le` adds `f 0≤H` and proves `f m≤H*2^H`.
Source: [FiniteCunninghamSegments](../source/phase9/FiniteCunninghamSegments.lean).

The definitions in namespace `Erdos1052Phase7.FiniteThreshold` are exactly

\[
\begin{aligned}
C(H)&=H2^H, &D(x)&=x^x,\\
T_L(H)&=64(L+1)D(C(H))^2,\\
H_0&=2, &H_{i+1}&=T_L(H_i),\\
A(L,K)&=2C(H_{2L+K})^2+4.
\end{aligned}
\]

These are `chainCap`, `denominatorCap`, `nextCutoff`, `cutoff`, and
`exponentCap`. `Erdos1052Phase3.ExactData.explicit_max_bound` states:

```lean
theorem explicit_max_bound (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    max a e ≤ exponentCap L0 K0
```

No positivity hypothesis on `a,e` is needed. `criticalVertices_card_le`
proves the actual critical-vertex count is at most `2*Ltotal+Ktotal`.
`critical_interval_of_large_exponent` derives the required interval-forcing
property from the balance and actual leaf bound. Tail bounds, rational gaps,
and interval forcing are proved inside the dependency chain rather than
included as unproved premises of the final theorem.

`Erdos1052Phase3.UnitaryNormalization.upstream_bounded_complexity_exponents`
transfers the bound to `max (padicValNat 2 n) (padicValNat 5 n)` under `hn,hr`
and bounds on `actualLeaves n` and `actualInternalExceptions n`.
`complexity_escape_of_large_exponent` and `upstream_complexity_escape`
give precisely the alternative `L0<Ltotal ∨ K0<Ktotal` when the exponent
exceeds the cap. They do not exclude either escape. Sources:
[FiniteThresholdRecurrence](../source/phase9/FiniteThresholdRecurrence.lean),
[ExactForestCutoff](../source/phase9/ExactForestCutoff.lean),
[ExactExplicitBound](../source/phase9/ExactExplicitBound.lean), and
[UpstreamExplicitBound](../source/phase9/UpstreamExplicitBound.lean).

## 7. Uniform tails without a complexity bound

Write `ratio S=∏(p+1)/∏p` and `S_T={p∈P : p≤T}`. In namespace
`Erdos1052Phase3.ExactData`, the following assume only `E : ExactData a e P`:

| Theorem | Conclusion |
|---|---|
| `reciprocal_tail_le_uniform_dyadic` | `Σ_{p>2^m}1/p ≤ (2(m+1)²+4)/2^m`. |
| `abundance_tail_le_uniform_dyadic` | `ratio P−ratio S_(2^m) ≤ (4(m+1)²+8)/2^m`. |
| `reciprocal_tail_explicit_modulus` | `Σ_{p>2^(2n+8)}1/p ≤ 2^(−n)`. |
| `abundance_tail_explicit_modulus` | `ratio P−ratio S_(2^(2n+8)) ≤ 2*2^(−n)`. |

`high_child_defect_sum_le_uniform_dyadic` and
`high_child_defect_explicit_modulus` bound the sum of actual Graham defects
over any `J⊆P` whose every child exceeds the corresponding cutoff, by the
same reciprocal-tail bound. Here
`grahamDefect p = 1−((p+1)/(p−1))*∏_{q∈children p}(1−1/q)`.
Leaves may occur in `J`; their defects are negative, so this is not a
nonnegativity assertion.

The separate `reciprocal_tail_le_of_leaves_le` assumes `0<T` and `Ltotal≤L0`
and gives `Σ_{p>T}1/p≤2L0/T`. The complexity-free `uniform_prefix_mass`,
for `m≤max a e`, gives
`2^m≤(16(m+1)²+40)*(∏_{p∈S_(2^m)}p)²`.
These constrain large-exponent supports; they do not supply an absolute
exponent cap. Sources: [ActualSmoothTail](../source/phase9/ActualSmoothTail.lean),
[SmoothTailModulus](../source/phase9/SmoothTailModulus.lean),
[GrahamPenaltyTail](../source/phase9/GrahamPenaltyTail.lean),
[ForestReciprocalTail](../source/phase9/ForestReciprocalTail.lean),
[UniformTailExclusion](../source/phase9/UniformTailExclusion.lean), and
[PrefixResolution](../source/phase9/PrefixResolution.lean).

## 8. Reduced prefix denominators and forced boundary extension

Namespace `Erdos1052Phase3.ExactData`. For a cutoff `T`, let `D_T` denote
`E.prefixRootProduct T`, the product of the roots of the actual lower forest.
Let `N_T=smoothNumerator S_T`, the product of all smooth multipliers in `S_T`.

`prefix_ratio_eq_root_quotient` proves `ratio S_T=N_T/D_T`, and
`prefix_smooth_coprime_root_product` proves `N_T.Coprime D_T`.
Thus `D_T` is a genuinely reduced denominator. `prefix_completion_equation`
is the exact natural-number identity

\[
(2^a+1)(5^e+1)N_T\prod_{p\in P\setminus S_T}(p+1)
=2^{a+1}5^eD_T\prod_{p\in P\setminus S_T}p.
\]

`prefix_integer_root_gap` gives `1/D_T≤2−ratio S_T`.
`prefix_uniform_five_root_gap` gives
`1/(4D_T²)≤2*5^e/(5^e+1)−ratio S_T`.
`uniform_prefix_root_mass` replaces the preceding section's denominator by
`D_(2^m)` in its quadratic lower bound. If `m≤a` and `m≤e`,
`uniform_prefix_root_mass_both` strengthens it to
`2^m≤(4(m+1)²+12)D_(2^m)`.

Namespace `Erdos1052Phase9.PrefixResolution` defines
`resolutionExponent D=2*(D²+4)+8` and
`resolutionCutoff D=2^(resolutionExponent D)`.
`Erdos1052Phase3.ExactData.forced_boundary_extension` proves that
`resolutionExponent D_H≤max a e` forces an actual `p∈P` with

\[
H<p\le\operatorname{resolutionCutoff}(D_H),\qquad
C(p)\subseteq\operatorname{lowerBoundaryRoots}(H).
\]

No independent cutoff-ordering premise is needed. The new vertex can be a
leaf, since an empty child set satisfies the containment. This finite
extension theorem does not prove that extension can iterate without changing
the source hypotheses, nor that every such extension is eventually impossible.
Sources: [ExactPrefixRootProduct](../source/phase9/ExactPrefixRootProduct.lean),
[ExactPrefixCompletion](../source/phase9/ExactPrefixCompletion.lean),
[PrefixRootCertificates](../source/phase9/PrefixRootCertificates.lean), and
[PrefixResolution](../source/phase9/PrefixResolution.lean).

## 9. Penalties, exact extra-child counts, and their limits

Namespace `Erdos1052Forest.NatForest`, source
[ForestCharges.lean](../source/phase9/ForestCharges.lean), contains
`sum_extra_children_add_card_roots`:

\[
\sum_{p\text{ non-leaf}}(\#C(p)-1)+\#\mathrm{roots}=\#\mathrm{leaves}.
\]

This counts extra children, not branching vertices. Choosing one child at
each non-leaf, `extraChildren_card` counts all the unchosen children;
`chargedVertices_card` says that these children together with the roots
number exactly the leaves. Unique parenthood makes those child sets disjoint.
`cutVertices_card` gives `#cutVertices = #leaves + #marked` when marked
vertices are internal and every unmarked internal vertex is unary.

Namespace `Erdos1052Phase4.GrahamPenalties` uses
`rho M Q R=M*R/(M*Q−2)` and `unaryRho M q=rho M q (q−1)`:

| Theorem | Exact conditions and bound |
|---|---|
| `unary_defect_eq` | `M*q−2≠0` gives `1−unaryRho M q=(M−2)/(M*q−2)`. |
| `unary_reset_penalty` | `M≥4`, `q>1` give `1/(2q−1)≤1−unaryRho M q`. |
| `unary_five_penalty` | `M≥10`, `q>1` give `4/(5q−1)≤1−unaryRho M q`. |
| `general_branch_penalty` | `M≥2`, `C≥1`, `q,r>1`, `Q=qrC`, `R≤(q−1)(r−1)C` give `(q+r−2)/(qr−1)≤1−rho M Q R`. |
| `branch_penalty_gt_reciprocal` | `K≥2`, `q,r>1` give `1/q<1−rho K (qr) ((q−1)(r−1))`. |
| `leaf_defect_negative` | `M>2` gives `1−rho M 1 1=−2/(M−2)<0`. |

`Erdos1052Phase6.MultiChildGraham.rho_split_finset` factors the local
ratio into an adjusted unary factor and the product of `(q−1)/q` over
every unselected child. `rho_lt_unselected_product` gives the strict bound
when there is at least one unselected child. Selecting a largest child thus
retains penalties from **all** smaller children, not only the smallest.

Namespace `Erdos1052Phase7.BranchDefectAggregation` has
`all_extra_children_defect_bound`, `cutoff_branch_defect_bound`, and
`rational_cutoff_branch_defect_bound`. Assume a nonempty finite branch family,
pairwise disjoint charged-child sets, every charged `q>1`, and
`rho_p<∏_{charged q at p}(1−1/q)`. If `n_B` counts charged children at most
`B>1`, they give

\[
\frac{n_B}{B+n_B}\le 1-(1-1/B)^{n_B}
<\sum_p(1-\rho_p).
\]

The formal hypotheses are explicit; a growing leaf count alone supplies no
lower bound on `n_B` at a fixed or controlled cutoff. Nor does distinctness
of primes alone supply a uniform positive reciprocal sum for arbitrarily
large chosen primes. This is the precise remaining bridge to an exclusion.

Finally, `Erdos1052Phase6.UnarySegmentLoss.unary_segment_sum_le` and
`unary_segment_product_defect_lt` assume rational `q_i≥3`, `M_i≥2`, and
`q_(i+1)+1=M_i q_i`, and give

\[
\sum_{i<n}(1-\rho_i)\le\frac1{q_0-1}-\frac1{q_n-1},
\qquad 1-\prod_{i<n}\rho_i<\frac1{q_0}.
\]

Thus long unary segments do not automatically create a fixed positive loss
per exceptional step. Sources: [GrahamPenalties](../source/phase9/GrahamPenalties.lean),
[MultiChildGraham](../source/phase9/MultiChildGraham.lean),
[BranchDefectAggregation](../source/phase9/BranchDefectAggregation.lean), and
[UnarySegmentLoss](../source/phase9/UnarySegmentLoss.lean).

## 10. Exact binary digits of dyadic-chain intercepts

Namespace `Erdos1052Phase9.DyadicChainDigits` defines `Path hs q z` by
successive equations `parent+1=2^h*child`. Its `offsets hs` starts at zero
and adds successive exponents; `exceptions hs` counts `h>1`, and `gapCount`
counts gaps larger than one between successive offsets.

`path_binary_defect`, for `Path hs q z` and a pure binary terminal
`z+1=2^r`, proves
`q+Σ_{s∈offsets hs}2^s=2^(hs.sum+r)`.
With every `h∈hs` at least one, `defect_bitIndices` proves
`(2^(hs.sum+r)−q).bitIndices=offsets hs`, and
`exceptions_eq_defect_gaps` identifies `exceptions hs` with the gap count
of those bit indices. These exact identities are formalized; an external
two-base digit-change theorem and its uniform application are not.
The terminal assumption is `2^r`, not an arbitrary `2^r5^u`.
Source: [DyadicChainDigits.lean](../source/phase9/DyadicChainDigits.lean).

## 11. Intercept arithmetic and the exact S-unit boundary

`Erdos1052Phase5.DoublingSignedSums.signed_subsum_ne_zero` assumes a
nonempty finite index set, a positive first natural weight, doubling up to
the largest selected index, and signs in `{1,−1}`. It proves the selected
integer signed sum is nonzero. This is the elementary nondegeneracy lemma,
not the Evertse–Schlickewei–Schmidt theorem.

Namespace `Erdos1052Phase7.InterceptSupport` defines
`intercept []=0`, `intercept (m::ms)=1+m*intercept ms`, and counts exceptions
as multipliers different from 2. `four_pow_exception_le_intercept` gives
`4^(exceptionCount ms)≤3*intercept ms+1` whenever each multiplier is 2 or
at least 4. For rational parameters with
`D*(A*(W−1)−β)=E+1`, the four terms

\[
DAW,\quad -DA,\quad -D\beta,\quad -E
\]

sum to one (`quotient_four_term_identity`); if `D,A,β,E>0`, every nonempty
subsum is nonzero (`quotient_four_term_nondegenerate`). Fixed arity and
nondegeneracy are established. Membership of all varying intercepts in a
single fixed finite-rank multiplicative group is not established from a
leaf bound. Applying ESS without that support control would overstate this
formal result.

`Erdos1052Phase8.InterceptPrimeCap.intercept_divisor_le_five_cap` assumes
already `a,e≤B`, `0<β<A`, `z≥3`, `q+β=Az`,
`q≤max(2^a+1,5^e+1)`, and `r∣β`, and concludes `r≤5^B+1`.
It is not a way to obtain `B` without an exponent bound.

Namespace `Erdos1052Phase8.InterceptSourceArithmetic` additionally proves:

| Theorem | Content with its material hypotheses |
|---|---|
| `component_five_budget_strict` | If `r≥1`, `2^r5^u≥4`, `β<2^H5^T`, `Q+β=2^H5^T(2^r5^u−1)`, `b<e`, and `(5^b+1)Q=5^e+1`, then `T+u+b<e`. |
| `intercept_five_valuation_identity` | If `b>0`, `T<e`, `5∤z`, `Q+β=2^H5^Tz`, and the same source equation, then `v₅((5^b+1)β+1)=T`. |
| `first_reset_intercept_two_valuation` | If `h≥2` and `β+1=2^m(2+2^hγ)`, then `v₂(β+1)=m+1`. |
| `actual_internal_intercept_control` | Exact arithmetic for `109→11→3` with multipliers 10 and 4, intercept 11, and 11 dividing neither source at `(a,e)=(18,4)`. |

The source file separately proves the corresponding `control_exactData`.
That control prevents confusing an internal intercept divisor with an
automatic source divisor. None of the valuation budgets yields a constant
exception count. Sources: [DoublingSignedSums](../source/phase9/DoublingSignedSums.lean),
[InterceptSupport](../source/phase9/InterceptSupport.lean),
[InterceptPrimeCap](../source/phase9/InterceptPrimeCap.lean), and
[InterceptSourceArithmetic](../source/phase9/InterceptSourceArithmetic.lean).

## 12. Analytic cores: what is formalized and what remains on paper

Namespace `Erdos1052Phase8.PositiveMonomialRigidity`:

| Theorem | Hypotheses and conclusion |
|---|---|
| `continuous_positive_of_nonzero` | A continuous real function positive at zero and nowhere zero is positive everywhere. |
| `factors_positive_of_nonzero_product` | Finitely many continuous factors positive at zero remain positive everywhere if their product is everywhere nonzero. |
| `positive_difference_slopes_equal` | `A,B>0` and `A exp(ut)−B exp(vt)>0` for every real `t` force `u=v`. |
| `positive_unary_difference_is_monomial` | Under the same hypotheses, also `A−B>0` and the difference is exactly `(A−B)exp(ut)`. |
| `source_monomial_slopes_zero` | `A,B,C>0` and `A exp(ut)=B exp(vt)+C` for every real `t` force `u=v=0`. |
| `zero_sum_block_preserved` | A finite zero-sum coefficient block with a common slope remains zero along the exponential line. |

Namespace `Erdos1052Phase9.TriangularPositiveCore`:
`positive_everywhere_of_nonnegative_boundary` concerns a **finite** family
of continuous real functions, positive at zero, such that whenever all are
nonnegative at a real point, all are strictly positive there; it concludes
global positivity. `positive_monomial_minus_sum_slopes` proves that
`A exp(ut)−Σ B_i exp(v_i t)>0` for every real `t`, with all coefficients
positive, forces every selected `v_i=u`.
`positive_monomial_minus_sum_is_monomial` also proves positivity of the
remaining coefficient and the exact resulting monomial formula.

The whole-real-line quantifier is essential to these statements. Positivity
only on a bounded interpolation interval is not the recorded hypothesis.
The external ESS theorem, extraction of suitable multiplicative templates,
and the complete fixed-support/triangular-intercept forest-finiteness
arguments remain paper arguments in this old package. The historical
manifest explicitly marks those full finiteness theorems and ESS as not
Lean checked. An explicit count of fixed-support solutions is also not an
exponent-height bound. Sources:
[PositiveMonomialRigidity](../source/phase9/PositiveMonomialRigidity.lean),
[TriangularPositiveCore](../source/phase9/TriangularPositiveCore.lean), and
[verification.json](../source/phase9/verification.json).

## 13. Source-support uniqueness

Namespace `Erdos1052Phase3.ExactData`:
`mem_iff_complete_source_reach` proves
`p∈P ↔ SourceReach a p ∨ FiveReach e p` from `ExactData a e P`.
`support_unique` therefore gives `P=Q` for any two exact data sets with the
same `(a,e)`. `binary_component_source_unique` only requires the same `a`
and allows different five-exponents; `five_component_source_unique` only
requires the same `e` and allows different binary exponents.
These uniqueness statements are useful for enumeration once exponents are
bounded. They do not themselves bound the exponents.
Source: [SourceSupportUniqueness.lean](../source/phase9/SourceSupportUniqueness.lean).

## Submission boundaries to preserve

The independent source cap, exact small-leaf classification, actual divisor
and leaf lower bounds, complete-quotient obstruction, explicit bounded-complexity
theorem, tail/prefix theorems, and the generic arithmetic/analytic lemmas are
concrete reusable units. Their source statements and dependencies should be
submitted with the hypotheses recorded above.

The old development does **not** prove a uniform leaf bound, the implication
“bounded leaves imply bounded exceptional internal vertices,” exclusion of
all complexity escape, or an unconditional proof of the parent H2. The
newly verified prime-ray and additional recovered-grid packages have their
own separate records and are not retroactively part of this historical
66-module verification claim.
