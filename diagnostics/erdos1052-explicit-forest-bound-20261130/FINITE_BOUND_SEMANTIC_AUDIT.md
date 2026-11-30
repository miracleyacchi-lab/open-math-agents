# Independent semantic audit of the finite explicit-bound integration

Date: 2026-11-30 (JST). Reviewer: the separate Task 1 research agent.

## Audit result

**Accepted as a full conditional formal theorem from ExactData.** The six
helper modules and the final `ExactExplicitBound.lean` have been read in
full, together with the original `ExactData` definition and the relevant
prior gap and finite prime-segment lemmas. No circular argument, hidden
exponent bound, hidden leaf-to-exception implication, or altered meaning
of `K` was found. The final theorem discharges the graph, source, gap,
tail, and cutoff-forcing obligations internally; only the stated leaf
and internal-exception bounds remain as additional assumptions.

This is independent semantic source review, supplemented by inspection
of the final successful axiom reports. The root agent supplies the fresh
combined compilation as separate execution evidence. The final-assembly
review is detailed in Section 7.

## 1. Exact input and parameter semantics

`BalanceCore.lean` defines `ExactData a e P` using precisely two fields:

1. every member of `P` is prime and different from 2 and 5;
2. `(2^a+1)(5^e+1) product(p+1) = 2^(a+1) 5^e product(p)`.

There is no structural-size bound, finite-interval forcing statement, or
exponent bound in this structure. The new construction `E.allForest` has
nodes exactly `P` and children exactly `ordinaryFactors (p+1)`. Closure,
strict descent, and unique parenthood are derived from the original
balance via the existing prime-valuation results. Thus no selected
subforest is substituted for the full two-source support.

The new definitions have the intended meaning:

- `Ltotal` is the cardinality of all actual terminal vertices; the prior
  checked partition identifies it with the sum of both source leaf
  counts.
- `smoothMultiplier p = 2^v2(p+1) 5^v5(p+1)`.
- `internalExceptions` filters the actual nonleaves by
  `smoothMultiplier p != 2`.
- `Ktotal` is the cardinality of that set. Leaves are excluded; a branching
  vertex whose multiplier is exactly 2 is also excluded.
- `criticalVertices` is the union of leaves, branch vertices, and
  internal exceptions. A branch with multiplier 2 is consequently
  included in this union, as required for pure-chain compression.

The bound `criticalVertices.card <= 2 Ltotal + Ktotal` is proved from
union cardinalities and the excess-child identity. It does not confuse
`L-r` with a lower bound for the number of branching vertices.

## 2. Actual finite graph cutoff

In `ExactForestCutoff.lean`, a noncritical actual vertex is proved to
have exactly one ordinary child and smooth multiplier 2. The complete
successor factorization then gives `p+1=2q`; no alternative parent or
selected prime factor is assumed in this step.

`exists_marked_pure_segment` uses strong induction on the *finite integer
label* to reach a marked descendant. Its proof explicitly retains every
intermediate prime vertex. The zero-step case is included. It neither
postulates an infinite ray nor assumes the endpoint's height in advance.

If there is no critical vertex in `(H,U]`, any actual vertex `p<=U`
descends through pure steps to a critical vertex `q<=p`. The interval
assumption forces `q<=H`. The checked finite Cunningham obstruction then
bounds the length by `q-2` and bounds `p` by `H*2^H`. Therefore the two
prefixes at `U` and `C(H)=H*2^H` are equal whenever `C(H)<=U`.

The relevant interval has the correct endpoints: it is open at `H` and
closed at `U`. A critical vertex exactly equal to `H` is a permissible
start of a pure segment. One exactly equal to `U` is forbidden by the
empty-interval hypothesis. This matches the disjoint intervals used in
the final pigeonhole step.

## 3. Finite reciprocal and product tails

`ForestReciprocalTail.lean` forms the induced upper forest of labels
strictly greater than `T`. Because parents have larger labels than their
children, the roots of this upper forest are a subset of the original
roots. The excess-child identity and pointwise child-count inequalities
prove that its leaf count does not exceed the original leaf count.
New truncated leaves are permitted; the proof does not incorrectly
assert literal inclusion of the two leaf sets.

For any nonnegative weight satisfying `2 w(parent) <= w(child)`, a single
selected child of each nonleaf gives an injective map by unique
parenthood. Thus twice the nonleaf mass is at most the total mass, and
the total mass is at most twice the leaf mass. Applied to
`w(p)=1/(p-1)`, the required doubling follows from the actual factor
`2q | p+1`. Positivity justifies all casts of natural subtractions and
all denominator cross-multiplications. Since every retained label is
an integer greater than `T`, its `p-1` is at least `T`.

The result is exactly

\[
\sum_{p\in P,\ p>T}\frac1p\le\frac{2L(P)}T,
\]

with only `T>0` assumed. The argument uses finite sets and sums throughout.

`ExactProductTail.lean` proves the exact cancellation identity

\[
F(S)=F(P)\prod_{p\in P\setminus S}\frac p{p+1}.
\]

Each cancellation denominator is positive because all actual vertices
are primes. The finite inequality `1-product f <= sum(1-f)` is applied
with `f(p)=p/(p+1)` in `[0,1]`. Together with `F(P)<2`, this gives

\[
F(P)-F(S)\le2\sum_{p\in P\setminus S}\frac1p.
\]

The coefficient 4 in the cutoff corollary is therefore the product of
the two independently proved factors 2. No logarithmic approximation,
infinite series, or convergence theorem is smuggled into the proof.

## 4. Moving-source rational gap

`ExactAbundanceGap.lean` derives both normalized source identities from
exact balance:

\[
(1+2^{-a})F(P)=\frac{2\cdot5^e}{5^e+1},\qquad
(1+5^{-e})F(P)=\frac{2\cdot2^a}{2^a+1}.
\]

Every actual subset satisfies `F(S)<=F(P)`, and both displayed source
factors are strictly greater than 1. The strict gaps needed for the
prior rational-gap lemma are consequently proved for *both moving
source exponents*. Neither `a` nor `e` is held fixed or given a bound.

The prior `UniformAbundanceGap.lean` has been reread. It proves that,
for natural `N,m` and positive integer `D`,

\[
N/D<2m/(m+1)\implies 2m/(m+1)-N/D\ge1/(4D^2).
\]

This is a genuine uniform statement in `m`. It splits into `m+1<=4D`
(integer numerator gap at least 1) and the complementary case
(`2-N/D>=1/D` dominates the moving source deficit). It does not assume
what it seeks to prove. Reduced fractions are unnecessary.

For an actual subset supported at most `C`, its positive unreduced
denominator is at most `C^C`, by `S subset [1,C]`, `card S<=C`, and a
product bound. Enlarging the denominator weakens the lower bound in the
correct direction. This yields the exact prefix gap
`1/(4*(C^C)^2)` used by the cutoff argument.

## 5. Numerical constants and recurrence

`FiniteCutoffNumerics.lean` proves

\[
C^C\le2^{C^2},\quad
x\ge2C^2+5\implies2^x\ge32(C^C)^2.
\]

Consequently `2/2^x <= 1/(16(C^C)^2)`. At

\[
U=64(L+1)(C^C)^2
\]

the tail term is strictly smaller than `1/(16(C^C)^2)`, since
`L/(L+1)<1`. Their sum cannot fill a gap at least `1/(4(C^C)^2)`.
The constants leave a factor-of-two margin; no equality case or numerical
rounding is involved. For the symmetric exponent `e`, the final assembly
must explicitly use `5^e>=2^e` to apply this common power-of-two estimate.

`FiniteThresholdRecurrence.lean` defines exactly

\[
C(H)=H2^H,\quad D(x)=x^x,\quad U(H)=64(L+1)D(C(H))^2,
\]

\[
H_0=2,\quad H_{i+1}=U(H_i),\quad
A(L,K)=2C(H_{2L+K})^2+4.
\]

It proves monotonicity and `U(H)>C(H)>=H` at every relevant cutoff.
If an exponent exceeds the cap, it is at least the required integer
threshold `2C(H_i)^2+5` for each `i<=2L+K`. One critical point in each
of those `2L+K+1` intervals gives that many distinct members, contradicting
the proved cardinality bound. The extra `+1` interval and the `+4/+5`
integer conversion are consistent.

The recurrence module deliberately has a forcing premise; its standalone
theorem is not the global ExactData theorem. The final module supplies
that premise for `x=max(a,e)` from Sections 2--5. In doing so it resolves
the two source cases internally. No forcing premise remains in the
public final theorem.

## 6. Dependency and verification boundary

The mathematical dependency order is acyclic:

1. ExactData and actual complete forest;
2. critical count, finite pure segments, uniform rational gaps;
3. finite reciprocal/product tails;
4. empty-interval contradiction, hence cutoff forcing;
5. finite interval counting, hence the explicit exponent cap.

The signed-subsums and external ESS results from Task 1 are not needed
for this explicit bound. A conditional bound under specified `L0,K0`
does not prove a bound on those structural parameters. Original H2 is
therefore still open even if the final conditional theorem is fully
kernel checked.

This audit is semantic source review. The root agent's fresh combined
build and axiom reports provide the separate execution evidence. Passing
a helper-module build alone does not prove that its premises have been
discharged in the final theorem.

## 7. Final assembly audit

The final file is `ExactExplicitBound.lean`, importing only
`FiniteCutoffNumerics`, `ExactProductTail`, and `ForestReciprocalTail`.
The two newly appended source-error lemmas in `ExactProductTail.lean`
were also reread. The `e` case explicitly proves `2^e<=5^e`, and thus
bounds its source deficit by `2/2^e`. The potential base-swap issue has
therefore been discharged.

The main forcing theorem has the signature

```lean
theorem critical_interval_of_large_exponent (E : ExactData a e P)
    {L0 H : ℕ} (hL : E.Ltotal ≤ L0) (hH : 2 ≤ H)
    (hx : 2*(chainCap H)^2+5 ≤ max a e) :
    ∃ q ∈ E.criticalVertices, H < q ∧ q ≤ nextCutoff L0 H
```

Its contradiction proof constructs the actual finite prefix at `U`,
derives its height cap from the empty critical interval, and proves that
its complement is exactly the actual tail above `U`. It applies the
leaf-controlled finite reciprocal estimate and then the finite product
estimate. If `a` is above the required threshold, it uses the moving
five-source target gap and the binary source error. Otherwise `max(a,e)`
being large forces `e` above the same threshold, and it uses the moving
two-source target gap and the five-source error. In either case, the
proved uniform gap contradicts the proved small-tail arithmetic.
There is no externally supplied `hgap`, `htail`, `hforce`, or endpoint
height premise in this theorem.

The final public conclusion is

```lean
theorem explicit_max_bound (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    max a e ≤ exponentCap L0 K0
```

It obtains the critical-set cardinality bound from the actual forest,
uses the preceding forcing theorem with `x=max(a,e)`, and applies the
finite interval counting lemma. Thus the theorem proves the announced
explicit formula with exactly the intended structural hypotheses.
Separate `explicit_bound_a` and `explicit_bound_e` projections follow.

The stronger signature does not require positive-exponent premises;
no positivity is needed in the final rational source identities, since
powers of 2 and 5 remain positive at exponent zero. A separate
`positive_explicit_max_bound` wrapper retains the original `a,e>=1`
formulation. This strengthening causes no domain or hypothesis loss.

`complexity_escape_of_large_exponent` is correctly a *necessary escape
alternative*: if `max(a,e)>A(L0,K0)`, then `L>L0` or `K>K0`. It does not
exclude either alternative. In particular, it must not be reported as
an unconditional bound for original H2 or as `bounded L => bounded K`.

The inspected final compiler log contains six axiom reports, all using
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or extra
axiom is reported. The source contains no admitted proof, external
oracle, unproved theorem assumption, or `implemented_by` replacement.
The final result closes the Phase 6 *formal-integration* gap for the
conditional explicit bound. It does not close the remaining structural
boundedness problem.
