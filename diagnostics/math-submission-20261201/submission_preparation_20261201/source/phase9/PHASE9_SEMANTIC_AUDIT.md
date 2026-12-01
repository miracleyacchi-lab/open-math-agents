# Independent semantic audit of the phase9 continuation

Research date: 2026-11-30 JST. Parent proof commit
`26c29e860ecabbe4c17f503d67c9d5a238317887`.

This audit distinguishes assembled paper theorems, checked Lean cores,
and finite arithmetic diagnostics. Original H2 remains open. No bound on
the leaf count, unconditional exception count, or absolute source
exponent has been obtained in this phase.

## 1. Triangular intercept criterion

The root review checked the whole proof in
`TRIANGULAR_INTERCEPT_CRITERION.md`, rather than only its analytic
lemmas. The following points are essential and are present in the proof.

- Bounds apply to the total leaf count, number of extra unary marks,
  number of positive polynomial terms, and total degree. All coefficient
  coordinates belong to one fixed group `<2,5,S>` across the class.
- Empty segments identify `q=z` before choosing a strict order.
  Every nonempty top refers only to its smaller bottom and smaller
  retained labels. Every bottom refers to its actual smaller children.
  Ordering *all* distinct top and bottom labels, including references
  across components, therefore gives a finite acyclic elimination.
- Ordinary prime labels are eliminated as polynomials. They are not
  covertly declared S-units and are not added to a changing group.
  Bounded term/degree data make the polynomial patterns finite.
- Minimal vanishing blocks yield nondegenerate equations only after
  normalization. For a `k`-term block the ambient rank is
  `(2+|S|)(k-1)`, not merely `2+|S|`.
- The two complete source identities hold on the entire real
  multiplicative interpolation line. At a time when all retained labels
  are nonnegative, all intercept polynomials are nonnegative. Positive
  source products and downward propagation force every label to be
  strictly positive. This proves the boundary premise without assuming
  the positivity it is meant to establish.
- The finite strictly-positive region is open and equals the closed
  nonnegative region. Its nonemptiness and connectedness of the real
  line give positivity everywhere. This exact abstract argument is
  checked in `positive_everywhere_of_nonnegative_boundary`.
- In the increasing dependency order, bottom labels become constants;
  tops become monomials because a leading positive monomial dominates
  each term of a positive finite monomial sum for all real times. The
  three new analytic lemmas in `TriangularPositiveCore.lean` have no
  external Diophantine axiom.
- Source monomial rigidity fixes both source exponents in each template.
  `SourceSupportUniqueness.lean` derives the uniqueness of the full actual
  support from the inherited complete-source reachability partition.

The resulting finiteness theorem is valid with its additional
certificate. A bound on leaves alone has not supplied that certificate.
The support-through-vertices corollary includes *all resulting segments
after marking*, and bounds multiplicity as well as the number of marks.
Neither condition is silently inferred from membership of intercept
prime factors in the original full support.

The degree-zero corollary bounds positive `G`-unit sum length rather
than prime support. Binary expansion supplies such a sum with exactly
`wt2(beta)` terms. The zero-cap case is covered by applying the main
theorem with `max(1,T0)`. Thus, on actual classes with a fixed leaf cap,
uniform boundedness of the maximum binary intercept weight is
equivalent to uniform boundedness of K. For sequences, finite classes
at each fixed digit cap give full divergence, not merely an unbounded
subsequence. In the reverse direction the inherited exponent bound and
`beta<q<=5^A+1<=2^(3A+1)` give the stated digit cap. These are paper
corollaries; neither an upper digit cap from leaves alone nor a
bounded-binary-run theorem is asserted. Multiplication by `A` or `1/A`
in the fixed group preserves minimum positive-unit additive length.

### Diagnostic examples

The inherited `109 -> 11 -> 3` example has affine intercept 11. It
prevents an unjustified claim that intercepts are coprime to every
intermediate prime. A previously checked full `ExactData` control
contains this chain, but has `e=4`, outside original H2.

The new split example was independently checked by complete trial
division up to the square roots: `63463,7933,3967,31` are primes and
their multipliers are `8,2,128`, with terminal value 32. The full
intercept is `1+8+16=25`; splitting at 7933 creates the lower intercept
`1+2=3`. This demonstrates failure of support preservation under
splitting. It is a local prime chain and is not claimed to solve both
source equations. These arithmetic checks are not counted as new Lean
theorems.

## 2. Exact reduced prefix denominator and forced extension

`ExactPrefixRootProduct.lean` cancels every child exactly once using
unique parenthood. It derives

\[
F(S_T)=N_T/D_T,\qquad N_T=2^{H_T}5^{V_T},
\qquad D_T=\prod_{r\in R_T}r,
\]

and proves coprimality of `N_T,D_T`. These use actual complete prefixes,
not a selected subset of their factors. The proof does not treat the
prime product as reduced before establishing cancellation and
coprimality.

`ExactPrefixCompletion.lean` identifies the prefix roots as the disjoint
union of visible complete-source roots and children supplied above the
cutoff. Its completion equation keeps both full source factors and all
remaining vertices. It makes no unary-complement assumption.

`PrefixRootCertificates.lean` applies the inherited rational-gap and
uniform-tail bounds to the proved reduced denominator. Its quadratic
root-product condition needs only `m <= max(a,e)`; its stronger linear
condition needs `m <= min(a,e)`. Neither conclusion is a root-count
bound.

`PrefixResolution.lean` was strengthened during review: containment of
the resolution prefix in the existing prefix suffices, by finite
product monotonicity. Equality is unnecessary. Therefore the final
forced-extension theorem assumes only actual `ExactData` and

\[
2D_H^2+16\le\max(a,e).
\]

It derives a prime `H<p<=2^(2D_H^2+16)` whose complete child set belongs
to the old boundary roots. No separate assumption comparing `H` to the
new cutoff remains. The new vertex can be a leaf, a unary parent, or a
branch. This last possibility list is why repeated extension is not a
proof of leaf divergence or its exclusion.

The denominator can change with every extension. Its dependence on
`D_H` cannot be replaced by a constant depending only on `L` without
another arithmetic proof. The theorem provides a finite expansion rule,
not termination of all such expansions.

## 3. Binary-defect identities and the effective reset lower bound

`DyadicChainDigits.lean` retains every local equation in the inductive
predicate `Path`. For internal exponents `h_i>=1` it proves

\[
(2^{H+r}-Q).\operatorname{bitIndices}
=[0,h_0,h_0+h_1,\ldots,H],
\]

under the explicit terminal equation `z+1=2^r`, and identifies the
exception count with nonconsecutive bit-index gaps. No primality or
complete-source conclusion is inferred from this abstract arithmetic
path.

The paper identification of `H+r` with the canonical binary length
requires `r>=2`; that premise is stated and checked by the strict
intercept bound. For quotient `Q=(5^(bp)+1)/(5^b+1)` with odd `p>=3`,
`Q=1 mod4`, so the number of one-runs in `Q` is exactly `K+2`.

The signed-power lemma treats carries and borrows explicitly. Adding
or subtracting one power of two can increase the one-run count by at
most one; all positive summands can be added before subtracting the
negative ones, keeping every intermediate subtraction positive. With
`k=wt(5^b+1)`, the even product `5^e+1` consequently has at most
`4k(K+2)-1` binary digit changes. Its base5 representation has two.

The primary Bugeaud--Cipu--Mignotte paper was opened independently by
the root and Theorem 3.1 checked. It is used only at `N>32`. Combining
the theorem with the preceding upper bound gives precisely

\[
K\ge\frac{1}{4k}
\left(\frac{\log\log(5^e+1)}{\log\log\log(5^e+1)+C}-2\right)-2.
\]

The constants are effectively computable in the cited theorem; a
numerical value of `C` is not produced here. This is a lower bound on
required resets. It does not give the upper bound asked for in the
unrestricted bounded-leaf problem.

The pure terminal assumption matters. With terminal
`2^r5^u-1`, `u>0`, the canonical binary walk includes the virtual tail
through `5^u`. The exact paper correction

\[
K_{\rm ar}(Q)=K_{\rm internal}+\mathbf1_{r\ge2}
              +K_{\rm ar}(5^u)
\]

prevents attributing all arithmetic resets to actual internal
exceptions. Internal multipliers containing 5 require separate
treatment. The inherited mod15 congruences are cited as inherited.

## 4. Quantitative ESS count and scope

The explicit fixed-support count uses `N=2L0`, `T=3^N+2`, and
`d=2+|S|`. Root review and a separate independent review checked all
overcounts: parent maps, source colours, empty patterns, raw polynomial
terms, term partitions, at most `T` blocks across the two equations,
direct-product group rank, and at most one exponent pair per template.
Support uniqueness makes that also at most one triple.

The result counts solutions for a common fixed support. It is not
shown to bound their heights, and a changing support set cannot be
substituted for the common-group premise.

## 5. Correction to the old weakened model

The phase8 integer-block model has `K_block=1` for its displayed edge
coefficients. It does not have an asserted actual-prime-forest `K=1`.
At `129 -> 65`, the displayed coefficient is 2 while the smooth factor
of 130 is 10. The corrected note makes this distinction explicit and
preserves the original text separately. Its finite telescoping and
limit2 calculation remain valid. No actual Lean theorem is changed.

## 6. Formal and external boundaries

The combined build is recorded separately in `verification.json` and
`fresh_build.log`; the 59 inherited Lean sources are checked byte for
byte against the parent manifest. External ESS and digit-change
theorems remain cited paper inputs, and are not new Lean axioms.

Original target definition `target_H2.txt` is unchanged. The phase7
explicit theorem `max(a,e)<=A(L0,K0)` remains fully checked. The new
conditional criteria and necessary extension rules do not remove its
leaf/exception hypotheses. No official H2 submission or automatic
69-branch search replay is made in this continuation.

Primary sources:

- Evertse--Schlickewei--Schmidt, Theorem 1.1:
  https://arxiv.org/pdf/math/0409604 .
- Bugeaud--Cipu--Mignotte, Theorem 3.1:
  https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf .
