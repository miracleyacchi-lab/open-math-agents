# Complete pure-equation obstruction: proved interfaces and audit

Date: 2026-11-30. New files only; phase4 sources are unchanged.

## What is newly formalized

`CompletePureFiveObstruction.lean` closes the equation-to-divisibility
interface that remained a stated input in phase4. Its principal theorem,
in namespace `Erdos1052Phase5.PureFiveChain`, is:

```lean
theorem no_pure_equation {b h R N : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hNeven : Even N) (hN : 0 < N) :
    ¬ Erdos1052Phase4.PureFiveChain.PureEquation b h R N
```

The equation being excluded is exactly

\[
2^h(5^b+1)(2^R-1)=5^b(5^N-1).
\]

No valuation, divisibility, primality, source-forest, or leaf-count
hypothesis appears in this theorem. The parameter \(h\) is any natural
number. Positivity of \(R\) need not be supplied: the proof itself
excludes \(R=0\) when \(N>0\). The positivity of \(N\) is essential;
\(R=N=0\) would make the equation \(0=0\).

## Deriving the exact exponent level

The generic helper `exact_five_divisibility_of_equation` works for
every natural \(b\), not just 1, 2, and 4. It derives

\[
5^b\mid2^R-1,
\qquad
5^{b+1}\nmid2^R-1.
\]

For the first assertion,
\(\gcd(5^b,2^h(5^b+1))=1\), so divisibility of the equation's
right side by \(5^b\) transfers to \(2^R-1\).

For the second, divisibility of \(2^R-1\) by \(5^{b+1}\) would
force that same divisibility on \(5^b(5^N-1)\). Canceling the
positive factor \(5^b\) would give \(5\mid5^N-1\), impossible
when \(N>0\). The formal proof justifies natural-number subtraction
and establishes this last impossibility in `ZMod 5`.

The following five exact orders are checked in Lean:

| Modulus | Exact order of 2 |
|---:|---:|
| 5 | 4 |
| 25 | 20 |
| 125 | 100 |
| 625 | 500 |
| 3125 | 2500 |

For \(b\in\{1,2,4\}\), the helper
`exact_exponent_divisibility_of_equation` therefore derives

\[
4\cdot5^{b-1}\mid R,
\qquad
4\cdot5^b\nmid R.
\]

These are now conclusions proved from the equation. Applying phase4's
checked propagation cycles gives the contradiction. No general
primitive-root theorem or lifting-the-exponent theorem is assumed.

## The complete-quotient arithmetic wrapper

`CompleteQuotientPureObstruction.lean` additionally proves:

```lean
theorem no_complete_quotient_pure_tail {b p Q h R : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hpodd : Odd p) (hp : 1 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1) :
    Q-1 ≠ 2^h*(2^R-1)
```

The exact multiplication identity defines the complete quotient without
any ambiguity from natural-number division. The proof sets
\(N=b(p-1)\), which is positive and even, and derives the displayed
pure equation by subtracting one from the quotient identity. Both
subtractions are justified: \(Q\ge1\) follows from its multiplication
identity, and every power of 5 is at least 1.

This result holds for every odd \(p>1\). Neither primality of \(p\)
nor primality of \(Q\) is needed. The helper
`equation_of_complete_quotient` separately exposes the exact algebraic
bridge from the two multiplication identities to `PureEquation`.

## Scope still outside these files

The previous paper-only arithmetic interfaces have now been closed:
the complete quotient plus its pure-tail identity gives the equation,
and the equation gives its exact five-adic and exponent-divisibility
levels. The theorem does not assume or prove that every unary ordinary
prime component has that pure-tail identity. Components with an
internal higher power of 2 or positive five-adic cost are not excluded
by this result. In particular, these files do not prove a universal
\(L_5\ge3\) or the original absolute upper bound on \(a\).

## Validation

Both new Lean files compiled with exit status 0 under Lean 4.33.1 and
the existing pinned Mathlib. The principal theorems and both interface
helpers report exactly `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `admit`, or new axiom is introduced. This records local
kernel verification; it does not assert external desk acceptance.

## Addendum: independent semantic audit of the actual-forest interface

The new root-authored file `PureForestQuotientObstruction.lean` was
inspected against `ForestCore.lean`, `ExactFiveForest.lean`, and the
arithmetic theorem above. The inspection found no hidden normal-form,
leaf-count, branching, or boundedness assumption.

`PureMultiplierTwoComponent F Q` means both of the following local
conditions, for every actual descendant of \(Q\):

- a vertex with empty child set has successor \(2^r\) for some natural
  \(r\);
- for every child \(q\) of a vertex \(p\), the exact equality
  \(p+1=2q\) holds.

The second condition itself forces the child set to have at most one
element: two children would satisfy \(2q=2q'\), hence be equal.
The definition therefore describes a pure multiplier-2 component
ending at a Mersenne leaf. In particular, it explicitly excludes a
positive terminal five-adic cost. This terminal condition is part of
the stated purity hypothesis, not a conclusion obtained merely by
counting internal exceptional steps.

`pure_component_normal_form` assumes \(Q\in F.\mathrm{nodes}\),
positivity \(p\ge1\) of its descendants, and those local conditions.
Strong induction on the natural vertex label derives

\[
\exists h,R\in\mathbb N,
\qquad Q-1=2^h(2^R-1).
\]

At a leaf, positivity gives \(r\ge1\), so
\(p-1=2(2^{r-1}-1)\). At a nonleaf, a member of the actual child set
is chosen. `F.child_lt` supplies the strict decrease required by the
induction, and \(p+1=2q\) gives \(p-1=2(q-1)\). No path shape,
length bound, selected-factor graph, or normal-form equality is an
input. Membership of \(Q\) also prevents vacuity of the descendant
conditions: the reflexive descendant is present.

`actual_five_component_not_pure` uses exactly the existing forest
`E.fiveForest`, whose node set is `E.D5` and whose children at \(p\)
are **all** `ordinaryFactors (p+1)`. `FiveReach` starts from all
ordinary source divisors and is closed under all ordinary successor
divisors. Each descendant belongs to `E.D5`, hence to `P`, and its
positivity is derived from the primality field of `ExactData`.
Consequently the actual-forest application has no extra graph or
positivity premise beyond `Q ∈ E.D5`.

The inspected theorem assumes `E : ExactData a e P`,
\(b\in\{1,2,4\}\), odd \(p>1\),
\(Q(5^b+1)=5^{bp}+1\), and \(Q\in E.D5\), and concludes
\(\neg\operatorname{PureMultiplierTwoComponent}(E.\mathrm{fiveForest},Q)\).
It does not require \(e=bp\) or that \(Q\) be a root: the arithmetic
obstruction is valid for any actual vertex with the indicated label.
When interpreting \(Q\) specifically as the quotient of this
solution's five-source, the corresponding \(e=bp\) and source-root
identification should be supplied by the source wrapper.

The subsequently added `actual_complete_quotient_not_pure` does exactly
this: it assumes `he : e = b*p` and `hQo : Ordinary Q`, derives
`FiveReach.source` from the complete quotient equality, and hence
derives actual `E.D5` membership. Its source membership is a conclusion,
not an additional forest assumption.

Thus the actual pure component now leads to the arithmetic normal form
by a proved descent, closing that interface as well. To pass from
"all internal multipliers equal 2" to the defined purity condition,
one must still establish that the terminal five-adic cost is zero;
the following additional file now formalizes that argument from the
complete quotient's residue modulo 5. The inspected theorem alone does
not exclude general unary components with resets or mixed costs, nor
assert \(L_5\ge3\) or an absolute bound on \(a\).

## Further completion: no assumption on the terminal five-adic cost

`MultiplierTwoSourceObstruction.lean` defines
`AllInternalMultiplierTwo F Q` using only the local internal-edge
equalities \(q+1=2z\) on actual descendants. There is no condition on
leaves in this definition.

The complete quotient gives \(Q\equiv1\pmod5\). If a descendant
satisfies \(q\equiv1\pmod5\) and \(q+1=2z\), then
\(z\equiv1\pmod5\). Induction on the actual descendant relation
therefore gives this residue at every descendant. A smooth terminal
successor \(q+1=2^r5^t\) cannot have \(t>0\), since
\(q+1\equiv2\pmod5\). Thus its terminal five-adic cost is zero,
and the already checked pure-component obstruction applies.

For the actual `E.fiveForest`, smoothness of a terminal successor is
also proved internally. The empty ordinary child set and the exact
ordinary-prime factorization give
\(q+1=2^{v_2(q+1)}5^{v_5(q+1)}\). The factorization's squarefreeness
prerequisite is derived from `ExactData`; no smooth-leaf hypothesis is
passed to the actual-source theorem.

The theorem `actual_complete_quotient_not_all_internal_two` takes:

- `E : ExactData a e P`;
- \(b\in\{1,2,4\}\), odd \(p>1\), and \(e=bp\);
- the exact identity \(Q(5^b+1)=5^{bp}+1\);
- `Ordinary Q`.

It concludes
\(\neg\operatorname{AllInternalMultiplierTwo}(E.\mathrm{fiveForest},Q)\).
The companion `actual_complete_quotient_has_non_two_edge` produces
an actual descendant \(q\) and an actual child \(z\) satisfying
\(q+1\ne2z\). In a unary component this is an exceptional internal
multiplier. Without a unary hypothesis, the witness can also occur
at a branching vertex; the theorem does not misidentify branching as
a unary reset.

This formally closes the \(K=0\) obstruction even when terminal
five-adic costs were initially unrestricted. `Ordinary Q` and the
complete quotient identity remain explicit source premises; deriving
them from a two-leaf hypothesis, when needed, is a separate reduction.
No bound on the number of exceptional internal steps is inferred.

The new file compiled with exit status 0, and its four principal axiom
reports are exactly `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `admit`, or new axiom is introduced.

