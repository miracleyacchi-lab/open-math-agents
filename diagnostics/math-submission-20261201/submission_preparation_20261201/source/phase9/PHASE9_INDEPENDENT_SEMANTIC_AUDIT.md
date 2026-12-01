# Independent semantic audit of the phase 9 prefix and count results

Audit date: 2026-11-30. Auditor: Task 1 agent, independently of the
authors of the prefix modules and the cardinality note.

## Verdict and scope

**Accepted.** The four new prefix Lean modules have the advertised
actual `ExactData` conclusions. The fixed-support cardinality formula
correctly counts solutions within a common fixed multiplicative group.
No hidden leaf cap, exception cap, source-height cap, or asserted
completion identity is substituted for a proved obligation.

This review reads the definitions, theorem signatures, and proof
connections, and independently checks the arithmetic and finite counts.
It also inspects the authors' compiler/axiom logs and records source
hashes. It is not represented as a duplicate fresh build of the entire
package; root is responsible for that integrated build. The exact file
hashes and log metadata are in `phase9_semantic_audit.json`.

The reviewed original equation is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.
\]

`P` is the actual finite set of distinct primes other than 2 and 5.
The children of a vertex are **all** ordinary prime factors of its
successor, and `M(p)` is the actual `2,5` valuation factor. The `K`
definition remains the number of internal vertices with `M(p)!=2`.
The new prefix conclusions do not take `L` or `K` as inputs.

## 1. Reduced root denominator and exact source completion

`ExactPrefixRootProduct.lean` proves cancellation first for a complete
finite forest, then instantiates it with the actual lower prefix.
Unique parenthood gives disjoint child sets, and their union is the
node set minus its roots. Thus every nonroot cancels exactly once.
The lower prefix really is closed under all children, because each
child is smaller than its parent. This supplies

\[
F(S_T)=\frac{N_T}{D_T},\qquad
N_T=\prod_{p\in S_T}M(p)=2^{H_T}5^{V_T},\qquad
D_T=\prod_{r\in R_T}r.
\]

All denominators are proved positive, including the empty-prefix
case `D_T=1`. Every root is an ordinary prime, so its product is
coprime to `N_T`. Consequently `D_T` is the actual reduced
denominator. It is not the product of every prefix vertex, and it
cannot silently be exchanged with that product in a later formula.
The theorem additionally proves that it divides the latter product.

`ExactPrefixCompletion.lean` characterizes boundary roots in both
directions. A prefix root that has a full-forest parent has that
parent above the cutoff. Conversely, a child of a higher parent has
no parent inside the prefix, by unique parenthood. The partition
into small true roots and boundary roots is disjoint. The actual
full roots are exactly the union of the **two complete** source
ordinary-factor sets. No selected-divisor source is substituted.

The completion identity

\[
(2^a+1)(5^e+1)N_T\prod_{p\in P\setminus S_T}(p+1)
 =2^{a+1}5^eD_T\prod_{p\in P\setminus S_T}p
\]

follows directly from original balance and finite cancellation, with
the common positive prefix denominator explicitly cancelled. No
assumption about the number or shape of remaining components is used.

## 2. Quadratic and linear root-product certificates

`PrefixRootCertificates.lean` applies the inherited uniform moving
source gap to the proved quotient `N_T/D_T`. The strict inequalities
below both moving targets come from actual normalized balance and
abundance monotonicity. The gap lemma needs a natural numerator and
a positive natural denominator; it does not need a bound on the
moving source exponent. Coprimality is additional information, not
an unstated hypothesis of that lemma.

The actual abundance tail is

\[
F(P)-F(S_{2^m})\le
\varepsilon_m=\frac{4(m+1)^2+8}{2^m}
\]

for **every** natural `m`. Combining the appropriate moving-target
gap with the source error gives

\[
\frac1{4D_{2^m}^2}
 \le\varepsilon_m+\frac2{2^a},\qquad
\frac1{4D_{2^m}^2}
 \le\varepsilon_m+\frac2{2^e}.
\]

The second inequality correctly weakens `5^e` to `2^e`. If
`m<=max(a,e)`, case analysis chooses whichever error is small, and
clearing the proved positive denominators gives exactly

\[
2^m\le[16(m+1)^2+40]D_{2^m}^{2}.
\]

When both exponents are at least `m`, the integer inequality
`N_T<2D_T` gives the stronger gap `1/D_T<=2-F(S_T)`. The source
deficit is at most `2/2^a+2/2^e`, so the tail plus both errors yields

\[
2^m\le[4(m+1)^2+12]D_{2^m}.
\]

The constants 40 and 12, the square in the first result, and its
absence in the second result all check. These are product/height
conditions on prefix roots, not lower bounds for their number.

## 3. Explicit next-vertex cutoff and boundary attachment

`PrefixResolution.lean` defines

\[
n=D^2+4,\qquad k(D)=2n+8=2D^2+16,\qquad U(D)=2^{k(D)}.
\]

The inherited finite modulus gives an abundance tail at `U(D)` of
at most `2/2^n`. If `max(a,e)>=k(D)`, one of the source errors is
at most `1/2^n`, because `n+1<=k(D)`. The elementary strict inequality

\[
12D^2<2^{D^2+4}
\]

follows from `D^2<2^(D^2)` and `2^4=16`; `D>0` ensures positivity
of the rational root-gap denominator. Thus `3/2^n<1/(4D^2)`.

For `D=D_H`, the **containment** hypothesis `S_U subset S_H` suffices
to transfer the tail to `S_H`, since all factors `(p+1)/p` exceed 1.
The moving-target gap would then be both at least `1/(4D_H^2)` and
at most `3/2^n`, which is impossible. This proves

\[
S_{U(D_H)}\subseteq S_H
 \quad\Longrightarrow\quad\max(a,e)<k(D_H).
\]

The theorem does not assume `H<=U(D_H)`. Its contrapositive provides
an actual vertex in `(H,U(D_H)]`, so that ordering follows when the
large-source premise holds. Choosing the least actual vertex above
`H`, every child is smaller than it and therefore already at or below
`H`. The proved boundary characterization puts every child in the
old boundary-root set. This is the full child set, including the
possibility that it is empty. It is not merely a choice of convenient
divisors.

The paper one-vertex updates also check: if `Q` is the child product,
`C` the product of all other old roots, and `p+1=M Q`, then
`D_H=Q C`, `D_new=p C=M D_H-C`, and `N_new=M N_H`. Hence
`G_new=M G_H-2C` for `G_H=2D_H-N_H`. Neither this update nor the
finite next-vertex bound gives a uniform cap on the number of updates.

## 4. Fixed-support cardinality formula

The separate root note `QUANTITATIVE_FIXED_SUPPORT_COUNT.md` fixes
`L0>=1` and a common finite `S`, puts

\[
N=2L_0,\qquad T=3^N+2,\qquad d=2+|S|,
\]

and proves the count bound

\[
3N[4(N+1)]^N T^{2T}
 3^{T(6T)^{3T}(dT+1)}.
\]

All count factors were independently checked:

- The temporary labelled parent-map, root-colour, zero-segment, and
  `c in {0,1,2}` choices are bounded by
  `3 sum_(n=1)^N [4(n+1)]^n <=3N[4(N+1)]^N`. Extra invalid maps
  only enlarge the count.
- A leaf top has at most three raw monomial terms. A branch top has
  at most the product of the child counts plus two. Induction bounds
  a subtree of size `n_v` by `3^n_v`. A full source product plus its
  two source-side terms therefore has at most `T` terms.
- A list of `m` labelled terms has at most `m^m` partitions, giving
  `T^(2T)` for the pair of source partitions. Every minimal zero
  block has at least two terms. Across at most `2T` terms there are
  at most `T` blocks.
- A block with `k` terms has `k-1` normalized variables and ambient
  group rank `d(k-1)`. The stated ESS bound is no larger than
  `exp((6T)^(3T)(dT+1))`, which is below the corresponding power of 3.
  Raising that bound to at most `T` blocks gives the displayed final
  exponent.
- The phase 8 positivity theorem fixes the exponent pair inside a
  ratio template. `SourceSupportUniqueness.lean` then proves that a
  fixed pair determines at most one actual support. Its four
  declarations use the inherited complete-source reachability
  equivalence and introduce no finiteness premise.

The count is uniform in the **choice of one fixed support set** of a
given cardinality. It is neither an exponent-height bound nor a
bound on the union over infinitely many varying support sets. The
note explicitly maintains both distinctions.

The primary ESS theorem was checked directly at printed pp. 807–808
of Evertse–Schlickewei–Schmidt, *Linear equations in variables which
lie in a multiplicative group*, Annals of Mathematics 155 (2002),
807–836, Theorem 1.1:
https://arxiv.org/pdf/math/0409604 . Its ambient direct-product rank,
nondegeneracy requirement, and bound match this use.

## 5. Numerical block-model erratum

The phase 9 note correctly distinguishes `L_block=2,K_block=1` in
the old displayed composite-block model from the actual valuation
multiplier statistic. In the second block family, an internal index
`i>=1` has successor `2(2^(i+2)+1)`. Its 5-adic valuation is positive
exactly when `i` is a multiple of 4. The first family contributes its
initial multiplier 4 and no later 5-adic exceptions. Therefore the
numerical count `1+floor(N/4)` in the correction is correct. It still
is not `K(P)` for an actual ordinary-prime forest.

This correction changes no Lean theorem or actual source assumption.
The old telescoping abundance formulas were independently checked
in the phase 8 audit and remain valid for their stated weakened block
model.

## 6. Relationship to the new triangular paper theorem

Task 1's `TRIANGULAR_INTERCEPT_CRITERION.md` is the new paper result,
subject to independent Task 3/root review. It is not certified by
the preceding audit of others' work. The root's three analytic
declarations in `TriangularPositiveCore.lean` do match its required
steps: finite-family positive-region connectedness and rigidity of
a positive monomial minus a finite sum of positive monomials. Their
signatures include the empty-sum case and do not assume source
finiteness or add an ESS axiom.

The complete triangular theorem, its positive-unit additive-length
corollary, and its canonical-intercept binary-popcount consequence
remain paper proofs. Their arithmetic hypotheses must not be omitted
when summarizing the result. Unrestricted `bounded L => bounded K`,
exclusion of leaf divergence, and H2 remain unproved.
