# Erdős 1052: branching S-unit support theorem and uniform forest tails

Research date: **2026-11-30 JST**. Parent proof commit:
`1cce877913a7feb6de4df15d19a2cc4767dd21ae`.

**Original H2 remains open.** This continuation proves a new conditional
finiteness theorem for general branching forests, handles their S-unit
degeneracies, and formalizes uniform tail and penalty estimates with no
leaf-count or exception-count bound. The parent explicit exponent theorem
is retained unchanged.

## 1. Main new paper theorem: general branching is now covered

Fix a leaf bound `L0` and a finite set `S` of primes other than 2 and 5.
Consider actual `ExactData a e P` with `a,e>=1`. Contract every unary
segment of the complete two-source forest. For each retained leaf or
branch, write its incoming segment as

\[
q=A z-\beta,
\qquad A=\prod M_i,
\qquad \beta=\sum_i\prod_{j<i}M_j.
\]

An empty segment has `A=1,beta=0`. Assume `L(P)<=L0` and that every
positive segment intercept has all its ordinary prime divisors in `S`.
Then

\[
\boxed{\text{Only finitely many triples }(a,e,P)\text{ occur}.}
\]

In particular, the actual internal exception count `K(P)` is bounded.
Neither `K`, unary lengths, multiplier sizes, nor source exponents were
bounded in advance.

The proof treats a bounded skeleton with `L+B<=2L0-1` vertices. Actual
prime labels are recursively eliminated as polynomials in fixed-group
coordinates. The expanded source equations may be degenerate; minimal
zero-sum blocks reduce them to nondegenerate ESS equations. ESS gives
finitely many monomial-ratio templates. Multiplicative interpolation
between two positive solutions sharing a template preserves both source
equations for **all real times**. Continuity and nonvanishing propagate
positivity from the roots through the skeleton. Bottom-up exponential
rigidity then fixes both source powers within each template.

The complete proof is in `BOUNDED_LEAF_INTERCEPT_SUPPORT.md`, with
independent audits in `BOUNDED_SUPPORT_INDEPENDENT_AUDIT.md` and
`POSITIVE_INTERPOLATION_AUDIT.md`. ESS is an external paper theorem, not
a new Lean axiom. The assembled finiteness theorem remains paper level.

### Exact characterization of the remaining bounded-leaf obstruction

Let `J(P)` be the largest ordinary prime divisor occurring in any
canonical segment intercept, using value 1 for zero intercepts and those
without ordinary prime divisors. For each fixed leaf bound:

\[
\boxed{K\text{ uniformly bounded}\iff J\text{ uniformly bounded}.}
\]

The forward direction uses the inherited explicit bound:

\[
L\le L_0,\ K\le K_0
\Longrightarrow J(P)\le5^{A(L_0,K_0)}+1.
\]

For sequences in the bounded-leaf class,

\[
\boxed{K(P_j)\to\infty\iff J(P_j)\to\infty.}
\]

Thus an unbounded-source-exponent family with bounded leaves must have
arbitrarily large ordinary prime divisors in its compressed intercepts.
**No uniform bound on `J` has been proved.** The desired implication
`bounded L => bounded K` without an additional support condition remains
open.

## 2. Uniform tails and high-child penalties: fully Lean checked

For every actual `ExactData a e P` and every natural `m`, with no bounds
on `L` or `K`,

\[
\boxed{\sum_{p\in P,\ p>2^m}\frac1p
\le\frac{2(m+1)^2+4}{2^m}.}
\]

Writing `F(S)=prod_{p in S}(1+1/p)` and `S_m=P intersect [1,2^m]`,

\[
\boxed{F(P)-F(S_m)\le\frac{4(m+1)^2+8}{2^m}.}
\]

The proof uses an exact finite leaf split, the actual smooth identity
`ell+1=2^h*5^t`, injectivity of leaf exponent pairs, and a finite grid
estimate. The paper-level smooth-leaf tail idea already occurred in the
parent research. The new contribution is the full actual-forest Lean
connection and these explicit dyadic bounds.

For any set of actual branches all of whose children exceed `2^m`,
the total linear Graham defect is bounded by the same reciprocal tail:

\[
\boxed{\sum_p(1-\rho_p)\le\frac{2(m+1)^2+4}{2^m}.}
\]

This follows from `1-rho_p <= sum_{q in C(p)}1/q` and unique supply.
At the cutoff `2^(2n+8)`, both the reciprocal tail and the corresponding
high-child defect sum are at most `2^(-n)`, by a finite induction.
Consequently branch count alone cannot force a fixed loss when all the
relevant child labels move beyond the cutoff. This is an upper estimate,
not the construction of an infinite family of actual solutions.

See `UNIFORM_SMOOTH_TAIL.md` and `UNIFORM_TAIL_CERTIFICATES.md`.

### An exact finite-prefix exclusion condition

Put `D_m=prod_{p in S_m}p` and
`epsilon_m=(4(m+1)^2+8)/2^m`. The source identities and rational gap give

\[
\frac1{4D_m^2}\le\varepsilon_m+2^{1-a},\qquad
\frac1{4D_m^2}\le\varepsilon_m+2^{1-e}.
\]

These yield rational certificates for a **certified complete prefix**.
In particular, if `m<=max(a,e)`,

\[
\boxed{2^m\le(16(m+1)^2+40)D_m^2.}
\]

The denominator can itself grow with the cutoff, so this necessary
condition is not an absolute exponent bound.

## 3. Complete quotient intercept arithmetic: fully Lean checked

For a complete five-source unary quotient, write

\[
D=5^b+1,\quad DQ=5^e+1,\quad Q+\beta=A(W-1),
\quad A=2^H5^T,\quad W=2^r5^u\ge4.
\]

With the hypotheses spelled out in `INTERCEPT_SOURCE_ARITHMETIC.md`:

- `2 beta<Q`; if `Q` is prime and `beta>0`, any prime dividing both
  `beta` and `5^e+1` divides the fixed `D`.
- If `r>=1` and `b<e`, then `T+u+b<e`.
- If `b>0` and the terminal `W-1` is not divisible by 5, then
  `v5(D beta+1)=T`; the needed `T<e` follows from the previous bound.
- After an initial pure doubling block of length `m` followed by a pure
  reset `2^h`, `h>=2`, the affine recursion gives `v2(beta+1)=m+1`.

These identities constrain the intercept without confining its prime
support. A checked actual control support at `(a,e)=(18,4)` contains
the chain `109 -> 11 -> 3`, with `A=40,beta=11`. Here 11 is an actual
internal prime and divides neither complete source. This is an
`ExactData` example, but its exponent `e=4` is outside the original H2
range and the root 109 is not a complete five-source quotient root.

## 4. Verification and provenance

The integrated fresh build succeeded under Lean **4.33.1**, pinned
Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**:

| Item | Result |
|---|---:|
| Total freshly compiled local Lean files | 59 |
| Parent Lean sources, SHA-256 unchanged | 50 |
| New Lean source files | 9 |
| Distinct audited declarations, cumulative | 246 |
| New distinct audited declarations | 46 |
| Raw axiom reports | 248 |
| Failed builds, admitted proofs, new axioms | 0 |

Every audited declaration uses only `propext`, `Classical.choice`, and
`Quot.sound`, or a subset. The new source files have no compiler warnings.
All local proof dependencies were rebuilt; old local `.olean` files were
not reused. The pinned Mathlib build was reused.

Run:

```sh
ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin python verify.py --mathlib /path/to/pinned/mathlib
```

Primary records are `verification.json`, `fresh_build.log`, `AUDIT.md`,
`PROVENANCE.json`, and `MANIFEST.json`. Historical top-level records are
preserved with the `PRIOR_PHASE7_` prefix. The original target definition
in `target_H2.txt` and all 50 parent Lean sources remain unchanged.

No official Left to Solve submission, lease operation, beat, note, or
claim of official acceptance is made. The separate conditional 69-branch
search was not rerun.

## 5. Exact remaining tasks

1. Prove an actual arithmetic restriction excluding unbounded intercept
   support `J` in the bounded-leaf class, or otherwise bound `K` there.
2. Exclude leaf-count divergence using complete source arithmetic. The
   new uniform tail shows that arbitrarily many large charged labels
   need not produce a fixed aggregate loss by count alone.
3. Only after removing those structural conditions can the inherited
   explicit bound settle the original absolute-`a` H2.

ESS primary source: Evertse--Schlickewei--Schmidt, *Linear equations in
variables which lie in a multiplicative group*, Annals of Mathematics
155 (2002), 807--836, Theorem 1.1:
https://arxiv.org/pdf/math/0409604 .
