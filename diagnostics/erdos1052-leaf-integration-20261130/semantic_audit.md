# Semantic audit of the actual binary-leaf theorem

## Verdict and exact exported statement

The reviewed source proves the claimed structural consequence from the
displayed exact-balance hypotheses. No forest, leaf-count, cardinality,
classification, compression, or exponent-bound hypothesis is hidden in
`ExactData` or in the final theorem.

The principal declaration in [H2BinaryLeaves.lean](H2BinaryLeaves.lean) is

```lean
theorem ExactData.three_le_binary_leaves
    {a e : ℕ} {P : Finset ℕ} (E : ExactData a e P)
    (ha : 0 < a) (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) :
    3 ≤ E.L2
```

Here `ExactData a e P` has exactly two fields:

1. Every member of the finite set `P` is prime and differs from 2 and 5.
2. The equality
   \[
   (2^a+1)(5^e+1)\prod_{p\in P}(p+1)
   =2^{a+1}5^e\prod_{p\in P}p
   \]
   holds in the natural numbers.

The wrapper `H2_three_le_binary_leaves` replaces `2 ≤ e` by `41 ≤ e`.
Neither theorem asserts or assumes an upper bound on `a`, `e`, or `P`.

## The leaf count is the actual complete component

[ExactBinaryForest.lean](ExactBinaryForest.lean) defines `SourceReach a q`
inductively: every ordinary prime divisor of `2^a+1` is reached, and every
ordinary prime divisor of `p+1` is reached when `p` is reached. It then sets

\[
D_2=\{p\in P:\operatorname{SourceReach}(a,p)\},\qquad
\operatorname{children}(p)=\operatorname{ordinaryFactors}(p+1).
\]

The set `ordinaryFactors n` is exactly the set of prime divisors of `n`
other than 2 and 5. The theorem `mem_D2_iff_reach` proves that intersecting
with `P` discards no reached prime. Thus the construction cannot omit a
source root or a successor factor.

`binaryForest_roots` proves the exact equality

\[
\operatorname{roots}(D_2)=\operatorname{ordinaryFactors}(2^a+1).
\]

Leaves are defined, not supplied: a node is a leaf precisely when its
ordinary child set is empty. Consequently

\[
L_2=\#\{p\in D_2:\operatorname{ordinaryFactors}(p+1)=\varnothing\}.
\]

[BalanceCore.lean](BalanceCore.lean) derives ordinary squarefreeness,
membership in `P`, unique parents, source/successor disjointness, and
strict child descent from the exact equality. The reason for uniqueness
is that an ordinary prime occurs at most once on the right: `P` is a
finite set of distinct primes and excludes both stopping primes. These
properties are not extra inputs to the exported theorem. The
`BinarySource` source and successor equations are constructed from actual
factorizations, with the ordinary exponents proved to equal one.

## Exclusion of the four exceptional exponents

[SmallExponentExclusion.lean](SmallExponentExclusion.lean) first derives
the exact identity

\[
\sum_{p\in P}v_2(p+1)=a\qquad(a>0).
\]

It does not assume a binary-component budget. The hypotheses `¬ 8 ∣ e`
exhaustively give the cases `e % 2 = 1`, `e % 4 = 2`, and `e % 8 = 4`.
The corresponding forced five-source primes are 3, 13, and 313; the latter
forces the further chain `313 → 157 → 79`.

The four exclusions use this exact total budget, actual source/successor
collisions, and, in the odd cases for `a = 2,6`, the full balance after
budget saturation determines `P`. The condition `e ≥ 2` excludes the
remaining `e = 1` possibilities. No finite search over unbounded `a` or
`e` replaces these arguments.

The final theorem assumes `L₂ ≤ 2` only temporarily for contradiction,
applies the proved complete-source classification, and excludes all four
resulting exponents.

## Comparison with the original H2 and scope boundary

The unchanged original target is recorded in
[target_H2.txt](../research_single_solution/target_H2.txt). It quantifies
over an integer `n` satisfying `Erdos1052.IsUnitaryPerfect n`, singles out
5 as its only repeated odd prime, requires `41 ≤ n.factorization 5`, and
includes `¬ 8 ∣ n.factorization 5`, additional congruence restrictions,
and the conclusion `padicValNat 2 n ≤ A` for one absolute `A`.

At the exact-balance level, the leaf theorem uses only `a > 0`, `e ≥ 2`,
and `8 ∤ e`; all the other exponent restrictions are unnecessary. Its
`e ≥ 41` wrapper retains the original five-exponent cutoff. This is a
weakening of the exponent restrictions for the structural conclusion,
not a modification of the original target.

**The literal `n` normalization is now formalized separately.**
[UnitaryNormalization.lean](UnitaryNormalization.lean) starts from the
literal definitions copied in
[UpstreamDefinitions.lean](UpstreamDefinitions.lean). In particular,
`IsUnitaryPerfect n` explicitly includes `0 < n`, so zero is not a
degenerate input. The normalization proves the unitary-divisor product
formula, proves `2 ∣ n` directly under the repeated-five hypothesis,
proves `0 < n.factorization 2`, and constructs

```lean
ExactData (n.factorization 2) (n.factorization 5) (ordinaryFactors n)
```

The same file proves
`n.factorization 2 = padicValNat 2 n` and identifies the constructed
binary leaf set with `actualBinaryLeaves n`. It then exports the literal
upstream-predicate consequence

```lean
theorem upstream_H2_three_le_binary_leaves
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5)
    (h8 : ¬ 8 ∣ n.factorization 5) :
    3 ≤ (actualBinaryLeaves n).card
```

Thus the earlier gap between the normalized identity and the literal
`n` hypotheses has been closed in this package. No unfinished upstream
evenness theorem or open conjecture is imported for that connection.
The omitted original H2 congruence hypotheses may be added harmlessly,
because the theorem needs fewer assumptions.

There is no contradiction inserted into the hypotheses. The weaker
`e ≥ 2, 8 ∤ e` regime has the previously checked exact-balance example
`a = 18`, `e = 4`,
`P = {3,7,11,13,19,37,79,109,157,313}`; its binary leaves are `{3,7,19}`.
This example is recorded in the earlier
[exact-balance controls](../research_internal_next/defect_fraction_checks.py)
and [source-closure controls](../research_internal_next/two_leaf_audit_checks.json).
It is not an example with `e ≥ 41`, and the theorem does not assert that
the original H2 regime contains a solution.

The result is **`L₂ ≥ 3` for each qualifying exact solution**. It gives
neither a universal upper bound on `L₂` nor a mechanism forcing a
contradiction for every sufficiently large `a`. The original
`∃ A, ∀ ... , a ≤ A` remains outside the proved scope.

## Complete two-source partition and total leaves

The subsequent file [ExactFiveForest.lean](ExactFiveForest.lean) constructs
the analogous actual five-source component `D5` and proves both

\[
D_2\cap D_5=\varnothing,\qquad D_2\cup D_5=P.
\]

Disjointness follows from source/successor uniqueness. Completeness is
proved by choosing a maximal omitted prime: exact balance supplies it
either from a source or from a successor. The former makes it reached;
the latter forces a strictly larger omitted parent, a contradiction.
No extra-component exclusion is assumed.

The full leaf set is defined directly as
`P.filter (fun p => ordinaryFactors (p+1) = ∅)`. The two proved set
identities give the exact count

\[
L_{\mathrm{total}}=L_2+L_5.
\]

For `e ≥ 5` and `8 ∤ e`, the same file proves `L5 ≥ 2`. Indeed, at most
one five-source leaf would give a singleton root 3, 13, or 313 in the
three exhaustive residue cases; the exact source factorization then
forces `e = 1,2,4`. Consequently `five_le_total_leaves` proves
`Ltotal ≥ 5` under `a > 0`, `e ≥ 5`, and `8 ∤ e`; its H2 wrapper uses
`e ≥ 41`. This is another structural lower bound, not an absolute bound
on `a`.

The final updated `UnitaryNormalization.lean` also identifies these sets
with `actualFiveLeaves n` and `actualLeaves n`, defined directly from
`ordinaryFactors n`. Under the same literal `hn`, `hr`, `he`, and `h8`
hypotheses displayed above, its exported declarations
`upstream_H2_two_le_five_leaves` and
`upstream_H2_five_le_total_leaves` prove, respectively,

\[
2\le\#\operatorname{actualFiveLeaves}(n),\qquad
5\le\#\operatorname{actualLeaves}(n).
\]

These conclusions concern the original integer's prime support; no
chosen forest or external graph premise appears in either wrapper.

## Verification scope

The semantic audit covered the four originally requested files and was
then updated after inspecting `UnitaryNormalization`, its copied
definitions, and the complete five-source partition. The definitions of
`NatForest`, `BinarySource`, and the ordinary-prime supply lemma were also
inspected. No additional numerical search or finite testing was used for
this audit. The root agent is performing the separate clean rebuild and
final axiom audit. Local kernel checking and semantic review are not a
claim of acceptance by the external official problem checker, and none
of the structural theorem names denotes a proof of the original `H2`
absolute-bound declaration.
