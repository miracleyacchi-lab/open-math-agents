# Erdős 1052 H2: irrational dyadic prime chains and effective uniform bounds

2026-11-30. Research-only. The original H2 is not solved; no Lean audit or upstream proof submission is claimed.

Assume a,e>=1 and P a finite set of distinct odd primes excluding 5, with the original balance
(2^a+1)(5^e+1) prod(p+1) = 2^(a+1)5^e prod(p).
Write F(P)=prod(1+1/p)=R(a,e)=2^a/(2^a+1)*2*5^e/(5^e+1).
The ordinary successor graph p -> q for odd q!=5 dividing p+1 is closed in P; each child occurs with multiplicity one and has at most one parent. Let L(P) be the longest ascending chain length (number of vertices), K(P)=|P|-L(P), M(P)=#{p in P:5|p+1}.

**Theorem:** For each K,M>=0 there is a computable A(K,M) such that all balances with K(P)<=K, M(P)<=M have a<=A(K,M), uniformly in e and prime sizes.

## Irrationality lemma

An infinite strictly increasing sequence of odd primes satisfying p_i+1=2^h_i p_(i-1), h_i>=1, has an irrational product prod_i(1+1/p_i).
Set H_i=sum_{j=1}^i h_j. Telescoping gives p_i/2^H_i=p_0-sum_{j=1}^i 2^(-H_j), and the product through i equals (p_0+1)*2^H_i/p_i. If its limit is rational then x=sum_{j>=1}2^(-H_j) is rational (0<x<=1). The binary expansion with ones at H_j is eventually periodic, including the nonterminating expansion of a dyadic rational. There are infinitely many ones, so their gaps h_j eventually repeat with some period m, whose sum is D. At an index j in that periodic tail, composition of a repeated block gives p_(j+(k+1)m)=2^D p_(j+km)-c for one fixed c and every k>=0. The affine map modulo the odd prime p_j is a permutation. Its orbit starting at 0 must return to 0, contradicting primality of the strictly larger p_(j+km). QED.

## Compactness argument

For any finite support with at most K vertices outside one chain, the reciprocal sum beyond an integer cutoff B is at most (K+2)/B: off-chain terms contribute K/B, and the chain has p_(i+1)-1>=2(p_i-1), so its large tail contributes at most 2/B. Consequently for g=(K+2)/B<1,
F(P<=B)<=F(P)<=F(P<=B)/(1-g). This bound needs neither exponent bounds nor assumptions on the number of primes.

Suppose actual solutions have a_j->infinity with K(P_j)<=K, M(P_j)<=M. Extract e_j fixed at e_0 or tending to infinity. Simultaneously stabilize each ordinary prime's membership in P_j and a chosen longest chain C_j, by a diagonal subsequence. Write S,C for the resulting sets. Then C⊆S, |S\C|<=K, at most M primes of S have 5|p+1, successor closure and multiplicity-one pass to S, and consecutive vertices of C satisfy the chain relation (membership on every finite initial interval stabilizes).
The uniform reciprocal tail above implies F(P_j)->F(S) (apply to log-products and then exponentiate). Therefore F(S)=2/(1+5^(-e_*)), using 5^(-infinity)=0.

This rational limit is not possible for finite S. For finite e_* the reduced target has odd numerator and denominator, while a nonempty F(S) has even numerator over odd denominator. For infinite e_* the target is 2, but the largest prime in a nonempty finite S remains in the denominator: no p+1, p in S, is a multiple of that largest odd prime. Empty S gives F=1.

Thus S and C are infinite. Every member of C except the first has its preceding chain vertex as an ordinary child. An additional ordinary child cannot lie earlier in C (its unique parent is already fixed); at most K such off-chain children can occur, each at just one parent. There are at most M vertices with 5|p+1. Past these finitely many exceptions, consecutive primes have p_i+1=2^h_i p_(i-1). By the irrationality lemma, the chain tail product is irrational. All remaining vertices form a finite set, whose product is rational. Contradiction with the rational limit. This proves a uniform bound, including e_j unbounded.

## Effective search

At integer B>K+2, enumerate every subset S of ordinary primes <=B satisfying successor closure, unique parents and multiplicity-one, K(S)<=K and M(S)<=M. Each is a union of disjoint rooted descendant closures; there are at most K+1 internal roots, and L(S) is the maximum depth of the root trees. These conditions hold for prefixes of all actual candidates. Let C_e=2*5^e/(5^e+1). For an actual a>=B, a necessary condition is
(1-(K+2)/B)*R(B,e)<=F(S)<=C_e.
Check this interval exactly for e_min<=e<max(B,e_min); for all larger e group into the single interval [(1-(K+2)/B)*R(B,max(B,e_min)),2]. If no prefix is feasible, a<=B-1. Double B until none is feasible. Termination follows from the same compactness argument on hypothetical feasible prefixes at arbitrarily large B: their intervals force a rational limiting product, while the structural hypotheses pass to the limit and forbid it. Grouped e>=B tend to infinity and cause no error in the limiting argument.

The companion Python program checks this using integer and Fraction arithmetic. Executed with e_min=41: (K,M)=(0,0),(1,1) give a<=31; (2,2) gives a<=63; (3,2) gives a<=255. Larger tested pairs had relaxed witnesses at B<=512, which are not actual balances. The general result is proved mathematically, not inferred from these tests.

## Consequences and limitation

For bounded e, M(P)<=e by the exact 5-adic ledger. Hence any unbounded-a sequence with bounded e must have |P|-L(P)->infinity. Even a chain of arbitrarily large length plus a bounded number of extra primes cannot suffice.
In the earlier general limit construction using the all-forest uniform tail, any infinite rational-product limit must have infinitely many 5-bearing vertices, infinitely many Mersenne terminal leaves, or at least two disjoint infinite ascending rays. Indeed with finitely many leaves all vertices are covered by their finitely many unique upward paths; if the infinite paths all eventually merge, there are only finitely many vertices outside one infinite chain, and the irrationality argument applies. With infinitely many leaves and finitely many 5-bearing vertices, infinitely many leaves are Mersenne primes.

No bound on K(P) or M(P) over all original H2 solutions is proved, so H2 remains open. Multiple infinite rays or unbounded numbers of 5-bearing vertices require additional mathematics.

Original H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
Related previous work: research note ERDOS1052_H2_INFINITE_LIMIT_AND_ESCAPING_PARENTS_20261129.md and fork PRs #26, #28, #39.
Graham, Unitariy Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317-322: https://www.fq.math.ca/Scanned/27-5/graham.pdf (original finite-chain method, not this irrationality theorem).
