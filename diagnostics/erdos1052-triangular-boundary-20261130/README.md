# Erdős 1052: positive intercept descriptions and exact boundary roots

Research date: **2026-11-30 JST**. Parent proof commit:
`26c29e860ecabbe4c17f503d67c9d5a238317887`.

**Original H2 remains open.** This continuation weakens the sufficient
S-unit hypothesis for bounded-leaf finiteness, identifies a necessary
binary digit-complexity escape, and proves exact finite-prefix extension
rules for every actual solution. It retains the fully checked explicit
bound `max(a,e)<=A(L0,K0)` from phase7 unchanged.

## 1. Bounded positive S-unit sum length suffices

Use the unchanged actual balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p,
\qquad a,e\ge1,
\]

where `P` is a finite set of distinct primes other than 2 and 5.
Canonical unary compression gives `q=A z-beta`, with `A` a positive
`{2,5}`-unit and nonempty-segment intercept `0<beta<A<q`.

Fix a leaf cap `L0`, one finite ordinary prime set `S`, and an integer
`T0`. If every positive canonical intercept is a sum of at most `T0`
positive elements of the **same fixed** group `G=<2,5,S>`, then only
finitely many actual triples `(a,e,P)` occur. In particular, `K` is
bounded in this class. The intercept itself need not belong to `G`;
its prime divisors are not restricted by this hypothesis.

Let `W2(P)` be the maximum number of one-bits in any canonical
intercept, using 0 for zero intercepts. Binary expansion is a sum of
positive powers of 2. Thus for actual classes with a fixed leaf cap,

\[
\boxed{K\text{ uniformly bounded}\iff W_2\text{ uniformly bounded}.}
\]

For every actual sequence with `L(P_j)<=L0`,

\[
\boxed{K(P_j)\to\infty\iff W_2(P_j)\to\infty.}
\]

The forward quantitative implication from a fixed exception cap remains
elementary: the inherited bound `max(a,e)<=A(L0,K0)` gives
`beta<q<=5^A+1<=2^(3A+1)`, so `W2<=3A+1`.
The other implication uses the new finite-class theorem and ESS; no
numerical exponent height bound is extracted from it.

More generally, for each fixed `G`, a bounded-leaf sequence with
`K->infinity` must have unbounded maximum *minimum positive G-unit sum
length* of its intercepts. Dividing an intercept by its smooth multiplier
preserves this minimum length. A numerical bound `beta/A<1` alone does
not control it. Bounded binary **run** count is a different hypothesis;
its short power representation has negative signs and is not covered
by this positivity argument.

These statements sharpen the necessary escape mechanism. **A leaf cap
alone has not been shown to bound `W2`, positive-unit sum length, or K.**

## 2. A more general triangular positive-polynomial criterion

The main paper theorem permits at most `R0` extra unary marks and
descriptions

\[
\beta_v=\sum_{\nu=1}^{s_v}u_{v\nu}
                \prod_{\ell\in\mathcal R}\ell^{d_{v\nu\ell}},
\quad s_v\le T_0,\quad\sum_\ell d_{v\nu\ell}\le D_0,
\quad u_{v\nu}\in G.
\]

Every referenced retained top or bottom label is strictly smaller than
the segment top `q_v`. The bounds `L0,R0,T0,D0` and the group `G` are
fixed across the class. Under this certificate the actual triples are
finite. Fixed intercept support is the degree-zero, one-term case;
bounded positive-unit sums are the degree-zero case without extra marks.

The proof identifies zero segments first, then eliminates all prime
labels through the strictly smaller dependency order. Minimal vanishing
blocks give finitely many ESS ratio templates over the fixed group.
Along a common-template interpolation, nonnegative configurations force
strict positivity by both complete source identities and downward
propagation. The finite positive region is open and closed, so it is the
whole real line. Positive monomial-sum rigidity fixes both source powers
within each template.

The entire criterion is a **paper theorem**, independently audited.
`TriangularPositiveCore.lean` checks its new analytic steps, and
`SourceSupportUniqueness.lean` checks the complete support's uniqueness
for fixed source exponents. No external ESS theorem is added as a Lean
axiom.

An additional corollary allows ordinary intercept factors outside `S`
to be retained actual vertices with bounded total multiplicity. Its
bounded marking must cover **every resulting segment after splitting**.
Membership of those factors somewhere in `P` does not establish this
certificate. The local prime chain `63463 -> 7933 -> 3967 -> 31` shows
why: its full intercept is 25, but splitting at 7933 creates intercept 3.

Full proof and audits:
`TRIANGULAR_INTERCEPT_CRITERION.md`,
`TRIANGULAR_CRITERION_INDEPENDENT_AUDIT.md`, and
`PHASE9_SEMANTIC_AUDIT.md`.

## 3. The exact reduced denominator of a complete prefix

For `S_T=P intersect [1,T]`, let `R_T` be the roots of its actual
descendant-closed forest. Put

\[
D_T=\prod_{r\in R_T}r,\qquad
N_T=\prod_{p\in S_T}M(p)=2^{H_T}5^{V_T}.
\]

Complete child cancellation and coprimality give, in Lean,

\[
\boxed{F(S_T)=N_T/D_T,\qquad\gcd(N_T,D_T)=1.}
\]

Thus the phase8 gap denominator, formerly the product of *all* prefix
primes, is replaced by its exact reduced root product.
The prefix roots split disjointly into visible true source roots and
boundary roots

\[
B_T=\{q\in S_T:\exists p\in P,\ p>T,\ q\in C(p)\}.
\]

For `U_T=P\S_T`, the exact completion equation is

\[
\boxed{(2^a+1)(5^e+1)N_T\prod_{p\in U_T}(p+1)
 =2^{a+1}5^eD_T\prod_{p\in U_T}p.}
\]

Both complete sources and all remaining vertices are retained; the
upper forest may branch arbitrarily.

Combining the exact denominator with the inherited uniform tail gives
the following checked necessary conditions, with no `L` or `K` premise:

\[
\boxed{m\le\max(a,e)\implies
2^m\le[16(m+1)^2+40]D_{2^m}^2,}
\]

\[
\boxed{m\le\min(a,e)\implies
2^m\le[4(m+1)^2+12]D_{2^m}.}
\]

These constrain root products, not root counts or leaf counts.

## 4. Every fixed prefix has an explicit next-extension threshold

For its positive root product `D_H`, set

\[
k(D)=2D^2+16,\qquad U(D)=2^{k(D)}.
\]

The final fully checked actual-forest theorem is

\[
\boxed{\max(a,e)\ge k(D_H)
\implies\exists p\in P:
H<p\le U(D_H),\quad C(p)\subseteq B_H.}
\]

There is **no separate assumption** comparing `H` with `U(D_H)`.
The proof uses the stronger containment statement

\[
S_{U(D_H)}\subseteq S_H\implies\max(a,e)<k(D_H).
\]

Consequently, sufficiently large source exponents require a new smooth
leaf or a new parent consuming some old boundary roots within a finite
explicit interval. All its multipliers and child subsets have a finite
range at that stage. Its child set may have size one: this result does
not force a new leaf at each extension.

The obstruction to a global conclusion remains visible. If a new
vertex consumes root product `Q` and leaves cofactor `C`, then
`D_old=QC`, `p+1=M Q`, and

\[
D_{\rm new}=M D_{\rm old}-C,\quad
N_{\rm new}=M N_{\rm old},\quad
(2D-N)_{\rm new}=M(2D-N)_{\rm old}-2C.
\]

The new root products and cofactors need not remain bounded or have
fixed prime support. No termination theorem for all such extensions
has been proved. See `EXACT_PREFIX_ROOT_COMPLETION.md` and the four
new prefix Lean modules.

## 5. Completely dyadic quotients: exact bits and required reset growth

For a complete unary path
`q_i+1=2^(h_i) q_(i+1)` with terminal `q_n+1=2^r`, `r>=2`, put
`s_0=0`, `s_j=sum_(i<j)h_i`, `H=s_n`, and `Q=q_0`. Then

\[
\boxed{2^{H+r}-Q=\sum_{j=0}^n2^{s_j}.}
\]

`DyadicChainDigits.lean` proves that its exact `Nat.bitIndices` list
is `[s_0,...,s_n]`, and the exception count equals the number of gaps
greater than one in that list. Primality is not assumed by this
arithmetic identity.

For `Q=(5^(bp)+1)/(5^b+1)`, `b in {1,2,4}`, odd `p>=3`, one has
`Q=1 mod4`. Its number of binary one-runs is `K+2`. The cited
Bugeaud--Cipu--Mignotte digit-change theorem, combined with an explicit
carry/borrow argument, yields effectively computable constants with

\[
\boxed{K\ge c_b\,\frac{\log e}{\log\log e}
\quad\text{for sufficiently large }e=bp.}
\]

This **paper-level lower bound** quantifies necessary exception growth.
It does not prove that the arithmetic path consists of ordinary primes,
nor that a branch must occur. A numerical value of the external
effective constant is not computed.

A terminal value `2^r5^u-1`, `u>0`, adds a virtual binary arithmetic
tail: `K_ar(Q)=K_internal+1_(r>=2)+K_ar(5^u)`. Thus the bound cannot be
assigned to actual internal exceptions alone while `u` varies.
Internal multipliers containing 5 are outside this dyadic result.
See `DYADIC_CHAIN_DIGITS.md` for the precise inequality and limitations.

## 6. An explicit number bound under the phase8 fixed-support hypothesis

The separate note `QUANTITATIVE_FIXED_SUPPORT_COUNT.md` makes the ESS
template count explicit. With `N=2L0`, `T=3^N+2`, and `d=2+|S|`, the
number of actual triples for the common fixed support is at most

\[
3N[4(N+1)]^N T^{2T}\,
3^{T(6T)^{3T}(dT+1)}.
\]

This counts solutions; it is not shown to bound the largest source
exponent. It does not bound a union of classes with changing support
sets. The finite term and block counts were independently audited.

## 7. Verification and the inherited explicit bound

Fresh integrated build: **66 Lean files**, including all **59 unchanged
parent Lean sources** and **7 new sources**. All local proof modules
were rebuilt with Lean **4.33.1** and pinned Mathlib
**0df444a360eaa60ab8c11dca51a86af692955474**. The pinned Mathlib build
was reused; old local proof `.olean` files were not reused.

| Verification item | Result |
|---|---:|
| Fresh local files compiled | 66 |
| Inherited sources, SHA-256 unchanged | 59 |
| New Lean source files | 7 |
| Distinct audited declarations, cumulative | 293 |
| New distinct audited declarations | 47 |
| Raw axiom reports | 295 |
| Failed builds, admitted proofs, new axioms | 0 |

Every reported axiom set is a subset of `propext`, `Classical.choice`,
and `Quot.sound`. New sources have no compiler warnings. The main
paper finiteness theorem, its digit corollary, the ESS count, and the
external digit-change application are not represented as fully
formalized Lean theorems.

The inherited elementary exponent cap remains

\[
n_*=2L_0+K_0,\quad C(x)=x2^x,\quad D(x)=x^x,
\]
\[
H_0=2,\quad H_{i+1}=64(L_0+1)D(C(H_i))^2,
\quad A(L_0,K_0)=2C(H_{n_*})^2+4.
\]

`ExactData.explicit_max_bound` proves `max(a,e)<=A(L0,K0)` from the
actual leaf and exception caps; `upstream_bounded_complexity_exponents`
supplies the original-number normalization. No change to these sources
or to `target_H2.txt` was made.

Reproduce the fresh build with

```sh
ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin python verify.py --mathlib /path/to/pinned/mathlib
```

Primary verification records are `verification.json`, `fresh_build.log`,
`AUDIT.md`, `PROVENANCE.json`, and `MANIFEST.json`.

## 8. Correction and exact remaining problem

The old weakened integer-block model in `UNIFORM_SMOOTH_TAIL.md`,
Section 6, has one exceptional *displayed block coefficient*,
`K_block=1`. This was not the actual prime-forest count `K(P)`.
At `129 -> 65`, the block coefficient is 2 while the smooth factor of
130 is 10. The wording has been corrected and the old text preserved
as `PRIOR_PHASE8_UNIFORM_SMOOTH_TAIL.md`. Its finite telescoping and
limit2 calculations, and all actual Lean tail theorems, are unchanged.

The bounded-leaf problem now requires an arithmetic argument bounding
positive-unit additive length, binary intercept weight, or another
bounded triangular certificate, or an independent upper bound on `K`.
The unrestricted problem also still requires excluding leaf-count
divergence. Neither task has been completed by the new necessary
conditions. Original H2 remains open.

No official Left to Solve submission, lease operation, beat, or note
was performed. The separate conditional 69-branch search was not rerun.

Primary external sources:

- Evertse--Schlickewei--Schmidt, *Linear equations in variables which
  lie in a multiplicative group*, Theorem 1.1:
  https://arxiv.org/pdf/math/0409604 .
- Bugeaud--Cipu--Mignotte, *On the representation of Fibonacci and
  Lucas numbers in an integer base*, Theorem 3.1:
  https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf .
