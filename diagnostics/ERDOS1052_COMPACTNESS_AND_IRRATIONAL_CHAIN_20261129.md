# Erdős 1052 H2: a compactness reduction and an irrational-chain lemma

Research note, 2026-11-29. **The original H2 is not proved.**
The statements below are mathematical deductions with explicit proofs;
no Lean-kernel verification is claimed.

## 1. Exact setting

Write

\[
n=2^a5^e\prod_{p\in P}p,\qquad a\ge1,\quad e\ge41,
\]

where P is a finite set of distinct odd primes other than 5. Assume the
actual unitary-perfect balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{1}
\]

The original H2 includes additional exponent restrictions. They can be
retained throughout but are not needed in the deductions below.

An ordinary prime means a prime other than 2 and 5. Exact prime
valuations in (1) imply successor closure and uniqueness: if an ordinary
prime q divides p+1 for p in P, then q belongs to P; it occurs to exponent
one there and in exactly one factor on the left of (1). In particular,
two distinct successors p+1 and r+1 cannot share an ordinary prime.

We use the already established, all-parity uniform-tail result: there is
a function T(B) tending to zero such that every actual support P obeys

\[
\sum_{p\in P,\ p>B}\frac1p\le T(B). \tag{2}
\]

One proof covers all large primes by unique upward paths from primes at
most B, and by paths from leaves of the form 2^k 5^t-1. The first
contribution is at most 2 pi(B)/B, and the second is bounded by the tail of
the convergent double geometric series sum_{k>=1,t>=0}4/(2^k 5^t).
This establishes T(B)->0 without relying on a fixed numerical cutoff.
The sharper existing B=10^8 certificate is not needed here.

## 2. An unbounded sequence forces an infinite persistent support

**Theorem 1.** Suppose there is a sequence of actual H2 solutions with
a_j tending to infinity. After passing to a subsequence, there are

- E in {41,42,...} union {infinity};
- an infinite set P_infinity of ordinary odd primes;

such that e_j=E for every j when E is finite, or e_j tends to infinity
when E=infinity; membership of every fixed prime p in P_j is eventually
constant; and

\[
(1+5^{-E})\prod_{p\in P_\infty}(1+1/p)=2, \tag{3}
\]

where 5^{-infinity}=0. The product converges. The set P_infinity is closed
under ordinary successors, and has no repeated ordinary factor within
one successor or shared ordinary factor between two distinct successors.

**Proof.** An unbounded integer sequence e_j has a subsequence tending to
infinity; if it is bounded, one value occurs infinitely often. Then use
diagonal extraction over the countably many primes to stabilize each
membership indicator. For fixed B<M, the finite sum over B<p<=M in the
limit support is eventually the corresponding finite sum for P_j, and
is therefore at most T(B). Letting M grow proves the same tail bound for
P_infinity. Since 0<log(1+1/p)<=1/p, both the finite-product sequence and
the limit product have uniformly small logarithmic tails. Their finite
prefixes eventually agree, so

\[
\lim_j\prod_{p\in P_j}(1+1/p)
 =\prod_{p\in P_\infty}(1+1/p).
\]

Divide (1) by its denominator to obtain

\[
(1+5^{-e_j})\prod_{p\in P_j}(1+1/p)
 =2-\frac2{2^{a_j}+1}.
\]

Taking the limit gives (3). Successor closure and the two collision
prohibitions are finite conditions involving fixed primes, hence are
preserved by eventual membership.

It remains to prove that P_infinity cannot be finite. If E is finite,
(3) would give

\[
(5^E+1)\prod_{p\in P_\infty}(p+1)
 =2\,5^E\prod_{p\in P_\infty}p.
\]

The right side has 2-adic valuation one. Since 5^E+1 has valuation one,
P_infinity would have to be empty. The remaining equality 5^E+1=2*5^E
would force 5^E=1, contradicting E>=41. If E=infinity, (3) would give
prod(p+1)=2 prod(p). Its 2-adic valuation permits at most one prime. The
empty support gives 1=2, and a singleton {p} gives p+1=2p, hence p=1.
Both are impossible. Thus P_infinity is infinite. QED.

### What this theorem does not preserve

Passing to an infinite support does **not** preserve the full original
source-generation identity. Fix q in P_infinity. Its unique supplier in
P_j might be a larger prime r_j with r_j tending to infinity. In the
limit, q then has no finite parent, even if it does not divide either
limiting source in the corresponding exponent-residue sense. An
additional root supplied only from an escaping parent must not be
silently treated as a genuine source root.

One can further stabilize a_j and e_j modulo every positive integer,
obtaining profinite exponent parameters. The divisibility or
nondivisibility of fixed source primes, including fixed prime-square
constraints, is then preserved by modular exponentiation. This does not
stop the escaping-parent phenomenon.

The exact budgets

\[
\sum_{p\in P_j}v_2(p+1)=a_j,\qquad
v_5(2^{a_j}+1)+\sum_{p\in P_j}v_5(p+1)=e_j
\]

also do not pass to a finite exact limiting equation merely from (2).
The reciprocal weights 1/p control a completely different sum from
v_2(p+1) or v_5(p+1). Uniform reciprocal-tail convergence cannot be
substituted for tightness of either valuation budget.

When E is finite, the second budget does yield a useful inequality.
Choose a further subsequence on which alpha=v_5(2^{a_j}+1) is constant;
this is possible because 0<=alpha<=E. Then

\[
\sum_{p\in P_\infty}v_5(p+1)\le E-\alpha. \tag{4}
\]

The inequality follows by applying the finite budget to each stabilized
finite prefix. Equality is not justified: some five-adic cost can escape
to primes tending to infinity. In particular, only finitely many members
of P_infinity have 5 dividing p+1.

## 3. An infinite prime chain has irrational abundancy

**Theorem 2.** Suppose p_0,p_1,... is an infinite sequence of odd primes
and k_0,k_1,... are positive integers satisfying

\[
p_{i+1}+1=2^{k_i}p_i\quad(i\ge0). \tag{5}
\]

Then the convergent product

\[
R=\prod_{i=0}^{\infty}(1+1/p_i)
\]

is irrational.

**Proof.** Put K_0=0 and K_n=sum_{i=0}^{n-1}k_i for n>=1. The recurrence
gives the exact identities

\[
\frac{p_n}{2^{K_n}}
 =p_0-\sum_{j=1}^{n}2^{-K_j},\qquad
\prod_{i=0}^{n}\frac{p_i+1}{p_i}
 =\frac{(p_0+1)2^{K_n}}{p_n}. \tag{6}
\]

Since K_j>=j, the series S=sum_{j>=1}2^{-K_j} converges and S<=1. Thus
p_0-S>=2, and (6) proves convergence with

\[
R=\frac{p_0+1}{p_0-S}. \tag{7}
\]

If R were rational, S would be rational. The binary expansion of S has
ones precisely in positions K_1,K_2,...; all these positions are distinct.
A rational binary expansion is eventually periodic, including the
possible eventual all-ones representation. Since there are infinitely
many one digits, their successive gaps k_i must be eventually periodic.
Hence there exist N>=0 and r>=1 for which k_{N+i+r}=k_{N+i} for every
i>=0.

Over one period, composition of the r maps x |-> 2^{k_i}x-1 gives one
fixed affine map x |-> A x-C, where A=2^D, D>=1, and C is an integer.
Consequently, q_t=p_{N+tr} satisfies

\[
q_{t+1}=Aq_t-C.
\]

Modulo the odd prime q_0, this affine map is a permutation of the finite
residue set, because A is a power of 2. The orbit beginning at q_0=0
therefore returns to zero at some positive time T. (One can take
T=q_0(q_0-1): use Fermat's theorem when A is not 1 modulo q_0 and a
translation when A is 1.) Thus q_0 divides q_T. But each step of (5)
strictly increases the prime: p_{i+1}>=2p_i-1>p_i. Therefore q_T>q_0,
contradicting the primality of q_T. This rules out rational R. QED.

This theorem does not assert that infinite chains (5) exist. It states
that any such chain, if it exists, cannot have rational abundancy.

## 4. A restricted obstruction for fixed-e limiting forests

**Corollary 3.** In Theorem 1 with finite E, it is impossible that the
limiting forest has finitely many leaves and exactly one infinite
connected component.

**Proof.** Every vertex has a finite descending path to a leaf, since
the prime values strictly decrease. Each leaf has a unique upward path,
since ordinary-prime ownership forbids two parents. With finitely many
leaves, the whole support is a union of finitely many such paths. Two
paths can merge but cannot subsequently split. There are therefore only
finitely many merging/branching vertices. By (4), there are also only
finitely many vertices with positive five-adic successor cost.

Beyond those finitely many exceptional vertices, the unique infinite
component is a single upward chain. Each vertex in this tail has exactly
one ordinary child and zero five-adic cost, so its successors satisfy
(5). Every other component and the initial part of this component are
finite. The total product is therefore a positive rational constant
times the irrational product in Theorem 2, and hence is irrational. This
contradicts the rational value 2/(1+5^{-E}) in (3). QED.

Every leaf l has l+1=2^k5^t. In the finite-E case only finitely many leaves
can have t>0 by (4). Therefore an unbounded sequence at fixed E must have
a subsequential limiting forest satisfying at least one of:

1. infinitely many Mersenne-prime leaves l=2^k-1; or
2. at least two infinite connected components.

This is a necessary alternative, **not** a contradiction. Infinitude of
Mersenne primes is not known, and products of two or more irrational
chain abundancies may be rational. Neither branch has been eliminated.
For e_j tending to infinity, even the finite five-cost condition (4) is
unavailable, so Corollary 3 cannot be applied directly.

## 5. Research consequence

Uniform reciprocal tails provide a correct compactness reduction and
force an infinite persistent prime set if a is unbounded. They do not by
themselves give a positive gap from 2. A completion needs an argument
that simultaneously handles escaping parents, exact valuation budgets,
multiple infinite components, and unbounded e. Replacing any of these
requirements by pointwise prime-membership convergence would leave a
gap in the proof of H2.

## Sources and status

The source setting and the H2 quantifier are those in the pinned public
reduction:
https://github.com/lefttosolve2/open-math-agents/blob/15c071194752bed19a2d0daaf555ea7fa0ee2b6d/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean

The previously proved successor-forest tail is recorded in the current
research branch as
`diagnostics/ERDOS1052_UNIFORM_FULL_PRIME_TAIL_100M_20261129.md`.

Theorems 1 and 2 and Corollary 3 above are self-contained deductions; they
do not cite or assume a 3-Higgs link. Graham's 1989 squarefree-odd-part
paper is relevant background for the chain method, but its classification
is not invoked to prove these statements:
https://www.fq.math.ca/Scanned/27-4/graham.pdf

No claim of novelty in the literature is made. No official H2 solution,
formal acceptance, or complete proof is claimed.
