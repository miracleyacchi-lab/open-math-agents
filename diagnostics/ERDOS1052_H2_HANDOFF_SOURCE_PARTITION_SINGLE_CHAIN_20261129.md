# Erdős 1052 H2: source partition and a computable uniform bound for one chain

Research handoff, 2026-11-29.

**The original H2 remains unproved.** This work proves a uniform-bound
theorem for a precisely stated structural subclass. Its main argument
handles arbitrarily large exponents; it is not inferred from a finite
list of excluded exponent families. No claim of novelty in the wider
literature is made.

## 1. Exact target and continuity

The unchanged target is the `H2` definition in
[the pinned public reduction](https://github.com/lefttosolve2/open-math-agents/blob/15c071194752bed19a2d0daaf555ea7fa0ee2b6d/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean),
Git blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. It asks for one
absolute upper bound on `padicValNat 2 n` for every integer satisfying
the exact H2 hypotheses, including the repeated-odd-prime condition,
`n.factorization 5 >= 41`, and all listed exponent restrictions.

The target is not replaced by the restricted theorem below. This branch
continues commit `d11b8be5b3d9720714e7523ee2c16b992e192aa0` and the earlier
[exact-root-dual and budget handoff](ERDOS1052_H2_HANDOFF_EXACT_ROOT_DUAL_BUDGETS_20261129.md).

The finite-exclusion objection is valid. For finitely many positive
`m_i != 2`, an exponent `a=2p`, where `p` is an odd prime larger than all
`m_i`, belongs to none of the families `m_i * odd`. These exponents are
not claimed to satisfy H2; they show why that exclusion method alone
does not give its required uniform bound.

## 2. Full source partition, with both exact budgets

The new deductions use a broader necessary setting: positive integers
`a,e`, a finite set `P` of distinct odd primes different from 5, and

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Every ordinary prime has valuation exactly one on the right. Thus it
occurs in exactly one source or successor factor on the left, and all
ordinary successor factors belong to `P`. If `q | p+1` for odd supported
primes, then `q<p`. Following the unique supplier of each prime upward
therefore reaches exactly one of the two sources. This partitions the
**whole** support into `P_A` from `2^a+1` and `P_B` from `5^e+1`.

Define

\[
\begin{aligned}
c&=v_5(2^a+1),&
b&=\sum_{p\in P_B}v_2(p+1),\\
d&=c+\sum_{p\in P_A}v_5(p+1),&
F_X&=\prod_{p\in P_X}(1+1/p).
\end{aligned}
\]

The exact budgets and cancellations give

\[
a=b+\sum_{p\in P_A}v_2(p+1),\qquad
e=d+\sum_{p\in P_B}v_5(p+1),
\]

\[
(1+2^{-a})F_A=\frac{5^d}{2^b},\qquad
(1+5^{-e})F_B=\frac{2^{b+1}}{5^d}. \tag{1}
\]

In particular, every exact balance satisfies

\[
\boxed{2^b<5^d<2^{b+1}},\qquad
d\ge1,\quad b=\lfloor d\log_2 5\rfloor,\quad 2d\le b\le3d-1.
\]

An elementary rational-product height argument also proves the universal
but deliberately coarse bound

\[
\boxed{e<4d\,2^{3d-1}}.
\]

Thus bounded `d` implies bounded `b,e`. It does not by itself bound the
remaining two-adic sum on `P_A`. Complete proofs are in the
[transfer and height note](ERDOS1052_CROSS_SOURCE_TRANSFER_AND_HEIGHT_20261129.md).

## 3. Main partial theorem: all fixed D, all exponents a

**Theorem.** For every fixed natural number `D`, there is a computable
natural number `A_D` such that every exact balance (E) satisfying

1. `d <= D`, and
2. `P_A` is empty or is one unbranched finite prime chain,

has `a <= A_D`.

`P_A` means the complete source-A forest. It cannot mean a selected path,
a truncated closure, or a tree with one root but several leaves. No
parity assumption on `e` is required.

### Why infinite chains cannot produce the limiting rational number

The essential lemma is that an infinite increasing chain of odd primes

\[
p_{i+1}+1=2^{k_i}p_i,\qquad k_i\ge1,
\]

has irrational product `prod_i (1+1/p_i)`. Put
`K_j=k_0+...+k_(j-1)`. Telescoping gives

\[
\prod_{i=0}^{N}(1+1/p_i)
 =\frac{p_0+1}{p_0-\sum_{j=1}^{N}2^{-K_j}}.
\]

If the limit were rational, the binary expansion with ones at positions
`K_j` would be eventually periodic. Its successive gaps `k_i` would
therefore be eventually periodic. Grouping one period gives a fixed
affine recurrence `q_(t+1)=2^L q_t-C` on a subsequence of the primes.
Modulo its first odd prime `q_0`, this is a permutation of a finite set.
The orbit of zero returns to zero after positive time. A later, strictly
larger prime is then divisible by `q_0`, a contradiction.

This reasoning includes the possible eventually-all-ones expansion of
a dyadic rational. It does not assert the existence of infinite prime
chains. If transitions also contain factors `5^t`, but their total cost
is bounded, only finitely many transitions contain a 5. Removing that
finite prefix reduces to the same lemma.

### Why a finite search tree covers every a

Fix `d`; the power band fixes `b`, and put `R=5^d/2^b`. For an actual
source-A chain prefix with product `F` and last prime `q`, full source
exhaustion and the growth of the chain give

\[
\boxed{F<R\le F\frac q{q-1}}. \tag{2}
\]

At the complete endpoint, `2^a+1=5^c q` implies `q-1<=2^a`, proving (2).
It propagates backward since every next prime `p` satisfies `p>=2q-1`
and

\[
F_{\rm next}\frac p{p-1}
 =F\frac{p+1}{p-1}\le F\frac q{q-1}.
\]

Consequently, candidate leaves and next primes have the finite bounds

\[
p_0\le\frac{R+1}{R-1},\qquad
p_{\rm next}\le\frac{R+F}{R-F}.
\]

Enumerate prime transitions `p=2^s5^t q-1`, total five-cost at most `d`,
retaining (2). This is a finitely branching tree that contains every
actual full chain with this `d`. An infinite path would have `q` tending
to infinity and therefore product exactly `R` by (2). The irrationality
lemma contradicts this. König's lemma implies that the whole tree is
finite.

The algorithm therefore terminates for **every fixed d**, without a
cutoff on `a`, prime size, or chain length. Take the maximum of
`b + sum v_2(p+1)` over the tree, also including `b` for the empty chain;
then maximize over `1<=d<=D`. This computes a valid `A_D`.

The [full single-chain proof](ERDOS1052_SINGLE_CHAIN_UNIFORM_BOUND_20261129.md)
also gives a separate compactness proof and an equivalent uniform-gap
formulation. Its [independent review](ERDOS1052_SINGLE_CHAIN_INDEPENDENT_REVIEW_20261129.md)
checks the theorem, the stronger envelope, and the stopping argument.
This is an independent check within this research session, not an
external peer-review or Lean acceptance of the complete theorem.

## 4. Exact implementation control and its restricted scope

The [exact tree program](erdos1052_single_chain_transfer_search.py) uses
integer arithmetic, `Fraction`, and deterministic trial division. The
observed run for `D=8` completes all eight trees, with 16 retained nodes
in total. It gives `a<=29` before the exact source-A endpoint checks, and
only the following endpoints afterward:

| d | b | a | Complete P_A |
|---:|---:|---:|:---|
| 1 | 2 | 2 | empty |
| 1 | 2 | 6 | {7,13} |

For these endpoints the B-side budget `b=2,d=1` forces `e=1,P_B={3}`.
The full proof by the possible one- or two-prime B forests is in the
single-chain note. The exact balances in this restricted `d<=8` subclass
are therefore precisely `60` and `87360`. Both lie outside H2's `e>=41`
residual class.

The [complete D=8 output](erdos1052_single_chain_transfer_D8.jsonl)
records every retained node. This is an implementation control for a
proved terminating procedure. It is not an inference about arbitrary
`d` or branching forests from eight numerical cases.

## 5. What was actually checked by Lean

The following auxiliary files were executed successfully, with axiom
reports containing only `propext`, `Classical.choice`, and `Quot.sound`:

| File | Checked scope |
|:---|:---|
| [Erdos1052SourcePartitionAlgebra.lean](Erdos1052SourcePartitionAlgebra.lean) | Power-band implications, conditional on the explicitly stated two source-product identities; positivity and forced-product consequences |
| [Erdos1052PrimeChainAffineObstruction.lean](Erdos1052PrimeChainAffineObstruction.lean) | A strictly increasing prime sequence cannot follow one fixed affine recurrence with power-of-two multiplier |
| [Erdos1052FinitePrefixObstruction.lean](Erdos1052FinitePrefixObstruction.lean) | An odd prime successor factor is smaller; a nonempty finite product over odd primes cannot equal `5^d/2^b` |

Pinned environment:

- Lean: `leanprover/lean4:v4.33.1`.
- `formal-conjectures`: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.

The full forest construction, height lemma, binary-expansion reasoning,
compactness proof, and finite-tree termination theorem have written
mathematical proofs here. They have **not** all been formalized in Lean.
The official H2 declaration has not been proved or submitted as solved.

Run the combined verifier with a prepared pinned environment:

```bash
OMA_FC=/absolute/path/to/formal-conjectures \
  bash diagnostics/check_erdos1052_source_partition_and_chain.sh --lean
```

Omit `--lean` to run only the arithmetic controls. The script writes
logs under `.oma/source-partition-chain` by default, accepts
`E1052_VERIFY_OUT` to change that output directory, and performs no
fetch, source checkout changes, or upstream submission.

The [observed verification record](ERDOS1052_SOURCE_PARTITION_CHAIN_VERIFICATION_20261129.txt)
includes source hashes, arithmetic summaries, and all actual Lean axiom
reports for the files above.

## 6. What still prevents a proof of H2

Two conditions in the main partial theorem remain additional conditions:

1. No absolute upper bound on the transfer `d` has been derived from H2.
2. General source-A forests can have branches and multiple components.

Individual irrationality is insufficient for the second issue: a product
of several irrational values may be rational. The
[multiple-chain barrier note](ERDOS1052_MULTIPLE_CHAIN_CANCELLATION_BARRIER_20261129.md)
gives an exact relaxed integer-chain example with rational product
`5^4/2^9`. Its terms are not all prime, so it is only a counterexample to
an expression-only inference, not a counterexample to H2 or to a genuine
multiple-prime-chain theorem.

The [general compactness note](ERDOS1052_COMPACTNESS_AND_IRRATIONAL_CHAIN_20261129.md)
also explains why stabilized prime membership and uniformly small
reciprocal tails do not retain the full source identity or the valuation
budgets: supplier primes and valuation weight can escape to infinity.
This obstacle must not be hidden by passing to a limit.

The next proof obligation is an inequality or obstruction that handles
branching **together with** the full source identities and both exact
valuation budgets, and that does not assume `d` bounded without proof.
Appending further isolated congruence exclusions is not a substitute
for this obligation.

**Status: genuine uniform boundedness proved for the stated single-chain,
bounded-transfer subclass; original H2 and Erdős 1052 remain open in this
work.**
