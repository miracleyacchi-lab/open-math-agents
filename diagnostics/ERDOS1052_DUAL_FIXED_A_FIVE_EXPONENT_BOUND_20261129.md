# Erdős 1052 H2: effective bound on e for any fixed a

**Research-only, 2026-11-29. The original H2 is UNPROVED.** Unchanged source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean

## Theorem

Suppose a,e≥1, P a finite set of distinct odd primes excluding 5, and the original balance holds:

    (2^a+1)(5^e+1) ∏_(p∈P)(p+1) = 2^(a+1)5^e ∏_(p∈P)p.

For each a≥1, define C=2^(a+1)/(2^a+1), and the explicit positive rational recurrence

    η_0=C−1=(2^a−1)/(2^a+1),
    M_k=ceil(2C/η_(k−1)),
    η_k=min(η_(k−1)/2, 2^k/((2^a+1)M_k^k))   (1≤k≤a).

Let E(a)=max{e≥0 : 5^e+1 ≤ C/η_a}. **Then every genuine solution has e≤E(a)**, regardless of how large the primes, a or e are. This is an effective conditional bound, not the absolute dyadic upper bound H2 seeks.

## Complete infinite-set proof

Define F(S)=∏_(p∈S)(1+1/p) and W(S)=Σ_(p∈S)v₂(p+1). Prove by induction on |S|=k≤a:

    W(S)≤a  ⇒  |F(S)−C|≥η_k.

For k=0, F(∅)=1 gives η_0. For k≥1, remove the largest prime p, put T=S\{p} and d=η_(k−1). Induction gives F(T)≥C+d or F(T)≤C−d.

If F(T)≥C+d, then F(S)>C+d. If F(T)≤C−d and p≥M_k, then

    F(S)≤F(T)+C/p≤C−d+C/M_k≤C−d/2.

If p<M_k, every prime in S is <M_k. Put N=∏_(q∈S)(q+1), D=∏_(q∈S)q (odd). The valuation W=v₂(N) lies in [k,a]. Since 2^a+1 and D are odd, the integer

    X=(2^a+1)N−2^(a+1)D

has v₂(X)=W exactly (its two summands have different valuations W≤a and a+1). Hence X≠0, |X|≥2^W≥2^k and

    |F(S)−C|=|X|/((2^a+1)D)
             ≥2^k/((2^a+1)M_k^k).

This establishes all induction cases and the explicit η_k. The eta values decrease with k.

Taking v₂ of the unchanged original balance yields W(P)=a, hence |P|≤a. Normalizing the same identity yields

    C=(1+5^(−e))F(P)
    C−F(P)=C/(5^e+1).

By the gap theorem C/(5^e+1)≥η_a. Rearranging gives 5^e+1≤C/η_a and proves e≤E(a). The proof treats **ALL** unbounded primes, not only tested ones.

## Corollary: finite exact enumeration for fixed a

For fixed a, only the finite range e=1,...,E(a) remains. For each fixed (a,e), any genuine prime support P is uniquely determined: start with all odd ordinary prime divisors of BOTH source factors 2^a+1 and 5^e+1, then close under all odd ordinary prime divisors of p+1. Every edge strictly decreases and source/successor closure follows from prime valuations in the original balance. Any additional supported p would have a larger predecessor, eventually reaching one of the source roots, a contradiction. Test the finite closure against the full integer identity.

Therefore fixed-a candidates can in principle be enumerated completely. A **uniform bound on a over H2 remains completely unknown**, so this is NOT a solution to H2 or Erdős 1052 and does not assert new historical priority.

## Exact arithmetic regression

The accompanying standard-library Python certificate diagnostics/erdos1052_dual_fixed_a_gap.py checks η_k with exact Fraction operations, all eligible prime subsets ≤79 with W(S)≤a for a=1..5, and known solutions 60 and 87360. The proven recurrence gives:

    a     E(a)    denominator_bits(η_a)
    1       1           4
    2       5          12
    3      20          48
    4     101         236
    5     600        1394
    6    4139        9610

The program emits FIXED_A_UNIFORM_FIVE_EXPONENT_BOUND_EXACT_AUDIT_ACCEPTED. These finite checks are regression evidence, not a substitute for the above mathematical induction. **No new Lean kernel audit has been run**. Upstream statement and H2 solved status unchanged.

Preceding research: https://github.com/miracleyacchi-lab/open-math-agents/pull/34 and https://github.com/miracleyacchi-lab/open-math-agents/pull/37.
