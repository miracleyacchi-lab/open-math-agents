# Independent audit of the fixed-exception S-unit argument

Date: 2026-11-30. This audit checks the complete paper
`bounded_exception_chains.md` and the elementary Lean lemma in
`DoublingSignedSums.lean`. The S-unit theorem is a cited paper theorem;
it is not introduced as a Lean axiom.

## 1. Exact chain expansion

For a unary chain write

\[
q_i+1=M_iq_{i+1},\qquad M_i=2^{h_i}5^{t_i},
\qquad h_i\ge1,\quad t_i\ge0.
\]

Its terminal value satisfies \(q_{ℓ}+1=L\), where
\(L=2^r5^t\ge4\). An exceptional internal step means precisely
\(M_i\ne2\). Hence every exceptional multiplier is at least 4.
Let \(K\) be the number of these exceptional steps. The number of
ordinary multiplier-2 steps is unrestricted.

With \(x=q-1\), an upward step is

\[
x\longmapsto Mx+M-2.
\]

The terminal list \([2,L]\) represents \(x=L-2\) with signs
\([-,+]\). An upward step with \(M=2\) multiplies all weights by 2.
An exceptional step replaces a list \((w_0,w_1,…)\) by

\[
(2,M,Mw_0,Mw_1,…).
\]

The signs remain alternating and begin negative. Prepending two
entries preserves the signs of all old entries. The two new terms
give \(-2+M\), and the scaled old terms give \(Mx\).

The list has exactly \(2K+2\) entries. Its entries are positive
\(\{2,5\}\)-smooth integers, all at least 2, and satisfy
\(w_{i+1}\ge2w_i\). At an exceptional step the first comparison is
\(M\ge4\), the second is \(Mw_0\ge2M\), and all remaining
comparisons are inherited after multiplication by \(M\).

No step identifies, deletes, or merges monomials. Strict increase
follows from doubling and positivity, so the list entries are distinct.

## 2. Nonvanishing of signed subsums

Induction gives

\[
\sum_{i<j}w_i<w_j.
\]

For any nonempty chosen set of indices, the largest chosen term has
greater absolute value than the sum of all other chosen terms.
Therefore every signed subsum with coefficients in \(\{-1,1\}\)
is nonzero. This covers arbitrary subsets, not only consecutive
blocks or the original alternating-sign pattern.

This elementary part is now formalized in
`Erdos1052Phase5.DoublingSignedSums`:

- `sum_range_lt_of_doubling` proves strict prefix dominance;
- `signed_subsum_ne_zero` proves nonvanishing below the largest
  selected index;
- `signed_subsum_ne_zero_of_subset_range` gives a finite-sequence
  formulation, requiring only adjacent inequalities within that range.

The Lean theorem assumes only a positive first weight and the stated
doubling inequalities. It does not assume nonvanishing as a premise.

## 3. Exact application of the S-unit theorem

Fix any positive integer \(b\), put \(D=5^b+1\), and assume the complete
source identity \(Dq_0=5^e+1\). It gives

\[
5^e-5^b=D\sum_{i=0}^{2K+1}(-1)^{i+1}w_i.
\]

Because \(q_0\ge3\), the source identity implies \(e>b\). Thus
the following normalized equation is well-defined even with natural
exponents; alternatively one may use integer exponents in the group:

\[
5^{e-b}+\frac{D}{5^b}
  \sum_{i=0}^{2K+1}(-1)^iw_i=1.
\]

The coefficients are fixed for fixed \(b,K\). The variables lie in

\[
\Gamma=\langle5\rangle\times
        \langle2,5\rangle^{2K+2}
       \subset(\mathbb Q^*)^{2K+3},
\]

whose rank is \(1+2(2K+2)=4K+5\). Coordinate independence and the
multiplicative independence of 2 and 5 justify this product-group
rank; it is not the rank 2 of a single scalar group.

Every nonempty vanishing subsum is excluded:

1. A subset omitting the first term would be a nonempty signed subsum
   of the \(w_i\), times the same nonzero coefficient \(D/5^b\).
   Section 2 excludes it.
2. A subset containing the first term, after multiplication by
   \(5^b\), would imply \(D\mid5^e\). But \(D\) is even and
   \(5^e\) is odd.

This is exactly the nondegeneracy hypothesis of Evertse,
Schlickewei, and Schmidt, Theorem 1.1. The primary paper defines
nondegeneracy using every nonempty subset of the terms, then gives
the bound \(\exp((6n)^{3n}(r+1))\) for a subgroup of rank \(r\).
Here \(n=2K+3\), \(r=4K+5\). Consequently only finitely many
vectors \((5^{e-b},w_0,…,w_{2K+1})\) occur for fixed \(b,K\).

Primary source: J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt,
*Linear equations in variables which lie in a multiplicative group*,
Annals of Mathematics 155 (2002), 807–836, Theorem 1.1 on page 808.
The theorem and definition on pages 807–808 were read directly in
[the authors' arXiv paper](https://arxiv.org/pdf/math/0409604).
The [journal record](https://annals.math.princeton.edu/2002/155-3/p04)
confirms the publication details.

## 4. Recovering the chain from the vector

Let \(m_0,…,m_K\) be the lengths of the pure multiplier-2 runs,
with zero-length runs allowed. Let \(M_1,…,M_K\) be the
exceptional multipliers in order from root to leaf. The construction
gives the recovery formulas

\[
\begin{aligned}
w_0&=2^{m_0+1},\\
M_{i+1}&=\frac{2w_{2i+1}}{w_{2i}}
 &&(0\le i<K),\\
2^{m_{i+1}+1}&=\frac{w_{2i+2}}{w_{2i+1}}
 &&(0\le i<K),\\
L&=\frac{2w_{2K+1}}{w_{2K}}.
\end{aligned}
\]

Each formula follows directly from the scaling and prepending rules,
including the cases \(K=0\) and zero-length intervening runs.
Unique factorization recovers each multiplier's powers of 2 and 5
and the terminal exponents. Reversing the chain recurrence then
recovers all its vertices. Therefore finite vectors give finite
complete chain tuples, not merely finitely many source exponents.

## 5. Scope and validation

The fixed-\(K\) finiteness argument is valid for every fixed positive
\(b\) and the indicated integer
chain family; primality restrictions select a subset and cause no
new issue. Taking a union over the three allowed values of \(b\)
preserves finiteness. The five-adic costs and lengths of pure runs
are allowed to vary in the proof.

The argument does not bound \(K\) uniformly. It shows that an
unbounded family of source exponents \(e\) in this class would need
an unbounded number of exceptional steps. A corresponding statement
about unbounded \(a\) requires an additional connection between
\(a\) and this five-source family. The ESS count bound does not
itself provide a numerical upper bound for the largest exponent.

`DoublingSignedSums.lean` compiled with exit status 0 under the pinned
Lean 4.33.1 environment. All three exported theorems report exactly
`[propext, Classical.choice, Quot.sound]`. There are no `sorry`,
`admit`, or new axioms. The chain expansion, reconstruction, and ESS
application in this audit are mathematical proofs; only the explicitly
listed dominance/nonvanishing lemmas are claimed as Lean-checked here.

