# A fixed-dimensional S-unit criterion for a full five-source unary component

Date: 2026-11-30 (JST). Continuation of Phase 6 Task 1.

**Status:** paper theorem using Evertse--Schlickewei--Schmidt (ESS), with
its elementary four-term nondegeneracy interface kernel checked in
`InterceptSupport.lean`. The external ESS theorem is not formalized here.
This note does not prove bounded total leaf count implies bounded exception
count in the actual two-source forest.

## 1. What is new after the existing Phase 6 segment audit

The prior `SEGMENT_AUDIT.md` established the exact affine intercept of a
unary segment and correctly identified its uncontrolled prime support as
an obstacle to compressing a variable-length chain into a fixed S-unit
system. We can now state a precise sufficient hypothesis on that intercept.
It gives a four-variable equation independently of the number of resets.
Its nondegeneracy follows from positivity, rather than the original
alternating expansion with `2K+3` variables.

Fix an integer `b >= 1`, put `D = 5^b + 1`, and consider a finite unary
chain with integer vertices at least 3:

\[
q_0=Q,\quad q_i+1=M_iq_{i+1}\ (0\le i<n),
\quad M_i=2^{h_i}5^{t_i},\quad h_i\ge1,\ t_i\ge0,
\]

\[
q_n=W-1,\qquad W=2^r5^u\ge4,\quad r\ge1,\ u\ge0,
\qquad DQ=5^e+1.
\tag{1}
\]

The terminal multiplier `W` is not counted as an internal multiplier.
All ordinary-prime restrictions may be retained, but are unnecessary for
this conditional theorem: the conclusion already holds for the integer
class (1). An incomplete factor of `5^e+1` cannot replace the full quotient.

Define

\[
A=\prod_{i<n}M_i,\qquad
\beta=\sum_{i=0}^{n-1}\prod_{j<i}M_j.
\tag{2}
\]

The previously established affine identity is

\[
Q=A(W-1)-\beta.
\tag{3}
\]

For `n>0`, the intercept is positive and odd: its first summand is 1 and
every later summand is even. Moreover `0 < beta < A`. For `n=0`,
`A=1` and `beta=0`. These cases must be separated in an S-unit application,
because a multiplicative group does not contain 0.

## 2. The conditional finiteness theorem

> **Theorem.** Fix `b >= 1` and a finite set `S` of primes different from
> 2 and 5. There are only finitely many complete chain tuples (1) for which
> either the chain has no internal step, or every ordinary prime divisor
> of its positive affine intercept `beta` belongs to `S`.
>
> There is no assumed bound on chain length, the number `K` of internal
> multipliers different from 2, any multiplier exponent, or the terminal
> exponents.

For a nonempty chain, substitute (3) into the complete source:

\[
\boxed{D\,AW-D\,A-D\,\beta-5^e=1.}\tag{4}
\]

There is also an explicit connection between the intercept and the
exception count:

\[
\boxed{4^K\le3\beta+1.}\tag{3a}
\]

For an empty multiplier word both sides equal 1. Prepending a multiplier
2 preserves `K` and replaces `beta` by `1+2 beta`. Prepending any
exceptional multiplier `M>=4` increases `K` by 1 and replaces `beta` by
`1+M beta`. The new right-hand side is at least four times its old
value, exactly the growth required for the new left-hand side. This proves
(3a) for every word. It is a lower bound for the *intercept itself*,
complementing the earlier lower bound for the different defect
`Delta=A-beta-1`. No upper bound for either quantity is inferred here.

This is a four-variable linear equation with fixed coefficient tuple
`(D,-D,-D,-1)` and positive coordinate tuple

\[
(AW,A,\beta,5^e).
\]

It is nondegenerate. Every subsum omitting `D AW` is strictly negative.
Every subsum containing `D AW` is at least the full sum 1, because omitted
terms are negative. Consequently every nonempty subsum is nonzero. This
argument has no dependence on `K` and permits arbitrary repeated or equal
negative magnitudes.

By the support assumption and oddness,

\[
\beta\in\langle 5,\{\ell:\ell\in S\}\rangle.
\]

Thus the coordinate vector belongs to the fixed group

\[
\Gamma_S=
\langle2,5\rangle\times\langle2,5\rangle
\times\langle5,S\rangle\times\langle5\rangle
\subset(\mathbb Q^*)^4.
\tag{5}
\]

Its rank is `2+2+(1+|S|)+1 = 6+|S|`. The use of this rank, rather than
`7+|S|`, is justified exactly by the proved parity of the intercept; 2 is
not needed in its coordinate group. The coordinates vary independently
in the ambient group, so the group rank is not 2.

ESS Theorem 1.1 applies to (4)--(5). It gives at most

\[
\exp\!\left(24^{12}(|S|+7)\right)
\tag{6}
\]

nondegenerate coordinate vectors, hence only finitely many `e` and root
values `Q`. For each fixed root integer `Q`, there are only finitely many
chains: all vertices are positive integers between 3 and `Q`, strictly
decrease down the chain, and each multiplier is determined by two
successive vertices. The terminal integer determines its two smooth
exponents uniquely. Therefore the complete chain tuples form a finite
set. The usual cardinality-versus-height distinction is retained: (6)
is not an explicit maximum for `e` or `K`.

### The zero-step case

If `n=0`, then `Q=W-1`, so

\[
DW-5^e=D+1,
\qquad
\frac{D}{D+1}W-\frac1{D+1}5^e=1.
\tag{7}
\]

This is a nondegenerate two-variable equation in
`<2,5> x <5>`, of rank 3. Both one-term subsums are nonzero; their full
sum is 1. ESS again gives finitely many solutions. Thus `beta=0` cannot
supply an omitted infinite family. The cases `beta=1` and `beta=5^v`
belong to the positive-intercept theorem with `S` empty and need no
exception.

## 3. A necessary escape condition for an unbounded residual family

For a positive integer `m`, let `P_ord^+(m)` be the largest prime divisor
of `m` other than 2 and 5, with value 1 if no such divisor exists. Give it
value 1 also at `m=0`, solely for stating the following sequence result.

> **Corollary.** In any sequence of complete quotient chains (1) with
> fixed `b` and `e_j -> infinity`,
>
> \[
> \boxed{P_{\mathrm{ord}}^+(\beta_j)\longrightarrow\infty.}
> \tag{8}
> \]

Indeed, fix an arbitrary finite cutoff `B`. Take `S` to be the finite set
of ordinary primes at most `B`. The theorem says that only finitely many
possible exponent values occur among solutions with no larger ordinary
prime dividing `beta`, including the zero-step case. Once `e_j` exceeds
the largest of those finitely many values, some ordinary prime divisor
of `beta_j` exceeds `B`. This is exactly (8).

The result is also uniform over a fixed finite set of `b`, particularly
`b in {1,2,4}`: take the finite union of the corresponding exceptional
sets of exponents. It applies directly to the unresolved genuine
five-source two-leaf quotient components if their exponents are unbounded.

It does **not** say that the least prime divisor of `beta_j` tends to
infinity, or that the number of distinct prime divisors must tend to
infinity. A single new, very large prime divisor can satisfy (8).
Uniform bounds on the *number* of solutions for each group, such as (6),
cannot be summed over infinitely many changing supports to obtain global
finiteness. Likewise `omega(beta) <= C` without a fixed finite support
is insufficient for the direct application above.

Together with the prior fixed-`K` result, an unbounded full-quotient unary
family therefore has two necessary features: its exception count is
unbounded, and its affine intercept acquires arbitrarily large ordinary
prime divisors. Neither feature is a contradiction by itself.

## 4. Why this does not yet close bounded leaves => bounded K

For a general actual forest, removing branching vertices gives at most
`2L-1` nonempty unary segments. Their equations are

\[
x_s=A_s z_s-\beta_s.
\]

A leaf bound controls the number of these equations, but the two source
products still contain all the variable intercepts. The present theorem
makes one missing invariant explicit in the full-quotient one-chain
case: a fixed finite support for `beta` would suffice, even without
bounding `K` first. No such support theorem follows merely from the
ordinary-prime closure or unique-parent property.

For example, the complete local ordinary-prime chain

\[
751+1=16\cdot47,\qquad47+1=16\cdot3,\qquad3+1=4
\]

has `A=256`, `beta=17`, and `751=256*3-17`. Its intercept has an ordinary
prime divisor 17 absent from this local prime support `{751,47,3}`.
All three displayed vertices are prime. This is a counterexample only
to the inference that local closure forces intercept support to lie in
the chain. It is not a complete two-source solution, a five-source
quotient solution, or a counterexample to H2.

At a branching vertex, multiplying several affine expressions produces
alternating terms. Unlike (4), the result need not have only one positive
term; the previously checked tree `1301 -> {3,7,31}` has a vanishing proper
subsum in its raw expansion. One must therefore also control degenerate
partitions when attempting to extend the present support criterion to
all branching skeletons. This note makes no claim that this extension
has been completed or that it is impossible.

The exact target remains:

\[
\forall L_0\ \exists K_0\ \forall\text{ actual ExactData solutions},
\quad L(P)\le L_0\Longrightarrow K(P)\le K_0.
\]

Here `K` counts **internal** vertices with smooth multiplier `M(p) != 2`.
A branching vertex with `M(p)=2` is not in `K`. The original balance,
both complete sources, ordinary primality, squarefreeness, and supply
uniqueness are retained. The displayed target remains unproved and is
not refuted by the examples in this note.

## 5. Primary source and verification

ESS: J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in
variables which lie in a multiplicative group*, Annals of Mathematics
155 (2002), 807--836, Theorem 1.1, printed page 808.

- https://arxiv.org/pdf/math/0409604
- https://annals.math.princeton.edu/2002/155-3/p04

The paper's definition of a nondegenerate solution and its theorem were
read directly for this continuation. It applies in characteristic zero
to a subgroup of a coordinate-wise multiplicative group of fixed finite
rank; its bound depends on the dimension and rank. No further assertion
about effective height bounds is taken from it.

`InterceptSupport.lean` proves:

- positive intercept for nonempty words and oddness for an even first
  multiplier;
- `beta < product M` for multipliers at least 2;
- `4^K <= 3 beta + 1` when each multiplier is 2 or at least 4;
- the general one-positive-term nondegeneracy lemma for arbitrary finite
  rational index sets;
- the exact four-term identity (4) and its nondegeneracy.

The external ESS application, rank calculation, finite-tuple conclusion,
and escape corollary remain paper proofs. Neither a bounded-leaf theorem
nor a general forest S-unit interface is claimed to have been formalized.
The six audited declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; there are no admitted proofs or added axioms.
