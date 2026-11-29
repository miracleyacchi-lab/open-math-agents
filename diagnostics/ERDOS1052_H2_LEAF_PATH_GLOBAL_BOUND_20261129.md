# Global leaf-path abundance bound for H2
2026-11-29 JST. Mathematical derivation and exact rational certificate. **H2 remains unsolved.**

Exact upstream parent checked on main: blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, merged PR #42923 (merge cc913ee9e59872de1983bc519cb412219c9a636f). H2 specifically has e>=41 and 8 not dividing e, with its additional exponent restrictions. No premises are changed.

## Statement (mathematical proof with executable finite certificate; not yet fully formalized)
Write the genuine balance
(2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p
where P is a finite set of distinct primes other than 2,5, a>=1, e>=41.
Then:
1. 3 belongs to P, regardless of parity of e.
2. If e is odd, a>=6 and each of 7,19,31,79 belongs to P (indeed each is a leaf).
These are universal necessary conditions, not the upper bound on a. The proof does not use a cutoff on a,e or on the support primes.

## Proof
The parent FiveSupport.simple_prime implies every odd prime other than 5 dividing a source or successor is in P, and no such prime occurs twice on the left. Draw directed edges p -> q whenever q in P divides p+1. Then q <= (p+1)/2 < p, since q is odd and p+1 even, so no cycles occur. A vertex has at most one incoming edge because otherwise q^2 divides the left side. Choose one outgoing edge at each non-leaf. These selected edges partition all vertices into disjoint finite paths, each ending at a distinct original leaf. A leaf q satisfies q+1=2^u 5^v, u>=1, v>=0. Every path can be read backwards starting at its leaf.

If 3 is absent, any prime p in P congruent to 2 mod 3 would force 3 through p+1, impossible. Thus all p in P are 1 mod 3. If e is odd, 3 divides 5^e+1; parent FiveSupport.no_nine and no_bad_simple_odd imply no other p+1 is divisible by 3 and every p other than 3 is 1 mod 3. The vertex 3 is isolated in the graph of successor edges: its successor 4 has no odd prime, and 3 cannot divide another successor. Remove it, contributing the factor 4/3 to abundance.

Let F(q)=(q+1)/q and B(q)=(q+1)/(q-1). Whenever p is the next (larger) vertex on a backwards path starting at q, p>=2q-1, so
F(q) B(p) <= F(q) q/(q-1) = B(q).
The terminal case F(q)<=B(q) holds. By induction, the product of F over any finite path beginning at q is at most B(q). Therefore the total abundance of all 1 mod 3 support primes is bounded by the product of B(q) over all possible distinct leaves q=2^u5^v-1 which are prime and 1 mod 3.

This *infinite* family admits an explicit tail bound. Enumerate u=1..13 and v=0..6 exactly by trial division; 21 possible leaves result (see JSON). For all omitted pairs with u>=14 or v>=7, M=2^u5^v>=4 and B(M-1)=1+2/(M-2)<=1+4/M. The sum of the increments 4/M over the union is at most
S=5/2^13+1/5^6=86317/128000000.
For any finite subcollection of increments x_i>=0 with sum<=S<1, product(1+x_i)<=1/(1-S): expand the product and bound the degree-k terms by S^k. This also bounds every finite set of omitted leaves. No primality guess is made about the infinite tail.

The resulting exact rational bound for all 1 mod 3 support factors is <7/4 (the computed bound truncated at 9 decimals is 1.680371929).

If 3 is absent, a=1 is impossible since 3 divides 2^1+1. If a=2, parent FiveDivisor.support_card_le gives at most 2 ordinary primes, each >=7, and the second (if present) >=11, so the total unitary abundance is at most (5/4)(1+5^-41)(8/7)(12/11)<2. If a>=3, it is at most (9/8)(1+5^-41)(7/4)<2. Contradiction in all cases. Therefore 3 must be present.

For odd e, the earlier verified odd-e dyadic lemma gives a=2 mod 4. If a=2, at most two ordinary primes including 3 and a possible prime >=7 give (5/4)(1+5^-41)(4/3)(8/7)<2. Hence a>=6.

To refine the path bound on 1 mod 3 primes, if p=kq-1 is the next larger vertex, k is even and k=2 mod 3, i.e. k=2 mod 6. Define recursively B_0(q)=B(q) and for q<=100000
B_d(q)=F(q) max({B(26q-1)} union {B_(d-1)(kq-1): k in {2,8,14,20}, kq-1 prime}).
For q>100000 use B(q). This is an upper bound by induction: a path may stop (the max is >=1); the four possible small multipliers are checked exactly; any k>=26 gives B(p)<=B(26q-1). Each B_d>=1. All calculations are rational. At depth 4, the exact box product times the generic infinite tail bounds the 1 mod 3 factors by approximately 1.504820435; including isolated 3 gives approximately 2.006427247.

For each q in {7,19,31,79}, if q is absent, the enumerated leaf factor B_4(q) can be omitted, since each of these primes is a leaf whenever present. Multiply the resulting product by (65/64)(1+5^-41) to allow ALL a>=6 and e>=41. The exact rational comparisons are strictly <2 for all four omissions. Thus all four primes must be present. Truncated values are 1.637631126, 1.856924905, 1.937878807, 1.992206278 respectively. The exact rational inequalities, not their decimal displays, are the certificates.

## Reproduction and proof status
- diagnostics/erdos1052_leaf_path_bound.js: standard JS, integer trial division and BigInt rational arithmetic.
- diagnostics/erdos1052_leaf_path_bound_result.json: actual run, 438 distinct trial-division calls, all assertions passed.
- diagnostics/Erdos1052LeafPath.lean: four new proof candidates (path_step, path_budget, smooth_leaf_increment, generic_rational_certificate).
- diagnostics/check_erdos1052_leaf_path_pinned.sh: pinned parent and axiom check. No Lean/lake executable available in this run; these new declarations are **not kernel verified**. The path decomposition, leaf enumeration, infinite geometric tail, and final no-3/mandatory-prime consequences require additional formalization.

Run node diagnostics/erdos1052_leaf_path_bound.js from this branch.
For Lean, fetch branch and copy the checker to .oma, as for previous diagnostics.
The public exact H2 page was inaccessible to the web reader this run; prior provided team notes were used, and parent PR/main verified via GitHub. No authenticated desk beat/note was performed.
No claim of mathematical priority: compare Graham (1989), Wall (1988) and other upstream reductions before claiming novelty.

## Next
The odd-e uniform global support bound is close to 2, yet still above it. Further exploit incompatibilities between the near-maximal prime paths, forced source orders, and the 5-adic budget. For even e the no-3 branch is now excluded mathematically; the single bad-residue prime or 3-root cases need separate path bounds. A uniform upper bound on a remains missing. Finite candidate rejection percentages are not proof progress percentages.
