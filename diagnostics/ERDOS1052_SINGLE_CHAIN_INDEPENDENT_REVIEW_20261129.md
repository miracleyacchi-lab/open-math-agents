# Independent mathematical review: bounded transfer, full single chain

2026-11-29. Reviewed by the analytical research subtask independently of
the source-partition / graph subtask.

**Verdict:** the restricted boundedness theorem and its effective finite
tree strengthening are mathematically valid under their stated
hypotheses. They are not a proof of the original H2.

## Hypotheses that must remain explicit

- The original exact unitary-perfect balance holds.
- P_A is the **whole** ordinary-prime component supplied by 2^a+1, with
  every ordinary successor included and unique ownership retained.
- P_A is empty or is one unbranched finite chain. A tree with one root
  and several leaves is not covered.
- The transfer d=v_5(2^a+1)+sum_{p in P_A}v_5(p+1) has a fixed bound D.

The two-source identities give

\[
R=5^d/2^b\in(1,2),\qquad
F_A=R/(1+2^{-a}),\qquad b<3d.
\]

For a full chain p_0<...<p_m, ordinary-successor closure implies
p_0+1=2^s5^t and p_{i+1}+1=2^{s_i}5^{t_i}p_i, with s,s_i>=1. There is
no additional odd child: it would belong to P_A and would contradict
the unbranched full-chain hypothesis.

## Review of the compactness proof

Each fixed finite prefix has product F<R. Its largest ordinary prime q
has valuation -1 in F: smaller odd primes p satisfy p+1<q, and q does not
divide its own successor. The same valuation in R is zero. Thus no
finite prefix can equal R.

The path bound prod(1+1/p)<(q+1)/(q-1) for a tail starting at q is valid
from p_{i+1}>=2p_i-1. It rules out first or next primes escaping to
infinity while F_A tends to R. It also rules out termination at a fixed
prefix. Nested infinite subsequences therefore produce an infinite
chain, whose finite prefix costs are all at most D.

Writing G_m for its product through p_m, the equality of the limiting
product with R can be made explicit as

\[
G_m\le R\le G_m\frac{p_{m+1}+1}{p_{m+1}-1}.
\]

Since p_m tends to infinity, the tail factor tends to one. Finite total
five-adic cost leaves a pure power-of-two chain after finitely many
vertices. The irrational-chain theorem then contradicts rational R.

## Review of the stronger effective envelope

Let q=p_m be the actual last prime and u=v_5(2^a+1). Full source
exhaustion in a single chain gives 2^a+1=5^u q, hence q-1<=2^a. Therefore

\[
R=F_A(1+2^{-a})\le F_A\frac q{q-1}.
\]

For a preceding prefix ending at q with product F and the next prime p,

\[
F_{\rm next}\frac p{p-1}
=F\frac{p+1}{p-1}
\le F\frac q{q-1},
\]

because p>=2q-1. Thus every actual prefix satisfies

\[
F<R\le F\frac q{q-1}. \tag{*}
\]

The first-prime and next-prime caps are respectively

\[
p_0\le\frac{R+1}{R-1},\qquad
p_{\rm next}\le\frac{R+F}{R-F}.
\]

The latter follows by imposing (*) on the extended prefix. These are
finite exact rational caps, not asymptotic estimates.

Construct the tree of smooth initial leaves and successive primes
respecting these caps, F<R, and five-adic cost at most d. It is finitely
branching and includes the full chain of every actual balance with this
fixed b,d. An infinite path would satisfy p_m->infinity and (*) at every
stage, so its product would be exactly R. Bounded five-adic cost and the
irrational-chain theorem forbid this. The tree is consequently finite
by the elementary finitely-branching-tree principle.

Exhaustive traversal therefore terminates for each fixed d and computes
an upper bound from max(b+sum_{p in node}v_2(p+1)). The empty chain is
handled separately by a=b<3d. Maximizing over 1<=d<=D is finite.

The optional endpoint test

\[
2^{b+\sum v_2(p+1)}+1
=5^{d-\sum v_5(p+1)}q
\]

can reduce the computed bound because every actual full chain satisfies
it. Completion of the other source forest P_B need not be checked for
this upper-bound calculation; retaining impossible completions only
makes the bound more permissive.

## Remaining limitations

Neither a fixed absolute bound on d nor the unbranched condition has
been derived from H2. Several infinite components can have a rational
product even when each separate component has irrational product; the
single-chain argument does not exclude them. The effective tree is a
proved terminating algorithm for the restricted class, not a universal
H2 enumeration.

This review establishes mathematical consistency. It is not a
Lean-kernel verification or a claim that finite numerical tests prove
the infinite-chain theorem.
