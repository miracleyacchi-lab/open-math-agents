# Erdős 1052 H2: infinite-limit obstruction with escaped-prime predecessors

**2026-11-29 — research only; official H2 remains UNSOLVED.** This is a global necessary condition for an unbounded sequence of exact H2 solutions, NOT a construction of such solutions or a proof that none exist. It builds on the all-prime tail and normalized-gap methods of research PRs #26/#28 and the exact original Left to Solve H2 statement.

## Original unchanged balance

For an actual sole-repeated-five unitary-perfect n, write n=2^a 5^e ∏_(p∈P) p, where a,e≥1, P is a finite set of distinct odd primes other than 5, and

    (2^a+1)(5^e+1)∏(p+1) = 2^(a+1) 5^e ∏p.       (E)

Its normalized form is

    H(P,e) := (1+5^(-e))∏(1+1/p) = 2-2/(2^a+1).  (N)

The official residual H2 imposes e≥41, 8∤e, and additional published congruences, then demands one absolute uniform bound on a.

## Self-contained all-parity UNIFORM tail

For every integer B≥3 let π(B) count primes≤B and define

    Γ(B) = 2π(B)/B
           + 4 Σ_(h≥1,t≥0; 2^h 5^t>B) 1/(2^h 5^t).

**Lemma:** Any P satisfying (E), without any restriction on a,e magnitudes, obeys

    Σ_(p∈P,p>B) 1/p ≤ Γ(B),     Γ(B)→0 as B→∞.

For an ordinary odd prime q≠5, (E) assigns exactly one q-factor across the two source numbers and all successor factors. In particular, any supported q has at most one larger supported predecessor r with q|r+1, and every edge strictly descends. Because r+1 is even, r+1≥2q and r−1≥2(q−1); a unique ascending ancestor chain grows geometrically in p−1.

Every large p>B can be followed down along any available ordinary odd successor until either a small supported q≤B or a terminal leaf ℓ>B is reached. Each small anchor has at most one upward parent chain, and its large ancestors contribute ≤2/B to Σ1/p. There are ≤π(B) such anchors. A terminal ℓ has no ordinary odd successor, hence ℓ+1=2^h5^t with h≥1,t≥0; all its ancestors contribute ≤2/(ℓ−1)≤4/(ℓ+1). Summing over ALL (h,t) with 2^h5^t>B (even composite candidate leaves, to overestimate) gives Γ(B).

The Chebyshev bound π(B)=O(B/log B) makes the first term→0, while the second is the tail of an absolutely convergent double geometric series (total Σ1/(2^h5^t)=5/4). Therefore the limit is uniform across all hypothetical actual supports and all unbounded exponents. This is NOT a finite prime scan.

A consequence useful for the limit is

    0 ≤ log F(P)−log F(P∩[1,B]) ≤ Γ(B),
    F(P):=∏_(p∈P)(1+1/p).

## Main conditional theorem: an INFINITE supported limit is necessary

**Theorem.** Suppose H2 is false and there is a sequence of ACTUAL H2 solutions (a_j,e_j,P_j) with a_j→∞. After extracting a subsequence there is an extended e_*=e0≥41 (eventually constant) or e_*=∞ (e_j→∞), and a set S of ordinary odd primes excluding5 such that:

1. For each fixed prime p, membership 1_(p∈P_j) eventually stabilizes to 1_(p∈S).
2. S is **infinite**, ∑_(p∈S)1/p converges, and the following convergent infinite product is exact:

       (1+5^(−e_*)) ∏_(p∈S)(1+1/p) = 2,       5^(−∞):=0.    (L)

3. S is successor-closed: if p∈S and q≠2,5 is an odd prime divisor of p+1, then q∈S; every q has at most one supported parent and no ordinary q² successor factor.
4. |P_j|→∞. If e_*=e0<∞, at most e0 primes p∈S can satisfy 5|p+1.

**Proof.** Any sequence of positive integers e_j has a subsequence constant or tending to infinity. Diagonalize further over the countably many binary indicators 1_(p∈P_j). For every fixed B, the product over p≤B eventually stabilizes. The uniform tail Γ(B) controls the logarithmic difference between this prefix and the full product, **uniformly in j**. Because Γ(B)→0, the full products converge to the convergent product over S. Formula (N), a_j→∞ and the selected e_j limit prove (L). Taking finite truncations of the reciprocal tail also gives ∑_(p∈S,p>B)1/p≤Γ(B), and hence convergence.

If S were finite, (L) would be impossible:
* For e_*=e0<∞, clearing denominators yields (5^e0+1)∏_(p∈S)(p+1)=2·5^e0∏_(p∈S)p. With S≠∅ the left side is divisible by 4, while the right side has exact v₂=1; with S empty the equality forces 5^e0=1.
* For e_*=∞, the equation becomes ∏_(p∈S)(p+1)=2∏_(p∈S)p. If S nonempty, its largest prime q divides the RHS but none of the LHS factors (odd distinct primes below q differ by at least 2); if S empty the product is 1≠2.

Thus S is infinite, so the number of P_j elements diverges by membership stabilization. Closure and predecessor uniqueness pass to the limit because each purported finite violation would occur eventually in all P_j, contradicting (E). Finally, when e_j=e0, the exact 5-adic budget

    e0 = v5(2^a_j+1) + Σ_(p∈P_j) v5(p+1)

allows at most e0 primes with 5|p+1, hence the same is true for S.

## The essential NEW obstruction: parents can ESCAPE to infinity

Take a further diagonal subsequence on a_j mod m and e_j mod m for ALL m≥1, yielding profinite exponents α,ε∈Z-hat. For each ordinary prime q≠2,5 define source indicators s₂(q),s₅(q)∈{0,1} by

    s₂(q)=1 iff 2^α ≡ −1 (mod q);
    s₅(q)=1 iff 5^ε ≡ −1 (mod q).

These are well-defined by reducing α,ε modulo the finite multiplicative orders of 2,5 at q. Put m(q)=1 iff some *fixed* p∈S satisfies q|p+1, else 0. Uniqueness ensures m(q)≤1.

The exact finite ordinary-q valuation balance implies the **defect-corrected limit equation**

    1_(q∈S) = s₂(q) + s₅(q) + m(q) + γ(q),    γ(q)∈{0,1}.  (D)

If γ(q)=1, q occurs in P_j eventually, is not supplied by either fixed source residue and has no predecessor fixed in S. Nevertheless the exact finite identity supplies a unique parent r_j∈P_j with q|r_j+1; this parent MUST satisfy r_j→∞. Otherwise a bounded parent would recur infinitely often and belong to S, contrary to m(q)=0. Conversely a parent escaping under these conditions creates γ(q)=1.

This is the decisive boundary subtlety. It is INVALID to take a finite-prime prefix limit and assert that every persistent small q has a source or a persistent parent. A missing γ may be supplied by an ever larger actual predecessor. The uniform reciprocal-tail estimate does NOT itself rule out such source/parent escape.

### What must be proved next

The failure of H2 would create an infinite reciprocal-summable, successor-closed, collision-free support with exact abundance 2 (or the e0-adjusted value), profinite source compatibility, and possibly escaped-parent defects. Proving that *no such structure can arise from genuine balanced supports* would resolve H2. Merely constructing an ABSTRACT locally compatible infinite forest would **not** disprove H2: it might have no approximating true unitary-perfect numbers.

This is a structural reformulation/necessary condition, not a proof of the original H2 uniform a upper bound and not a proven sufficiency/equivalence for arbitrary abstract infinite forests. No Lean 4 kernel check has been executed for the new compactness theorem.

## Independent exact arithmetic

The self-contained Python stdlib script diagnostics/erdos1052_infinite_limit_compactness_audit.py sums the **entire** infinite smooth leaf tail by a finite rational geometric expression; verifies exact Γ(B) for B=100,1000,10000,100000,1000000; and checks the bound against known genuine 5-component controls 60,87360,146361946186458562560000. It also checks small finite product-2 impossibility as regression. These finite computations are NOT the infinite compactness proof.

Sources:
- Unchanged official parent: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
- Previous all-prime tail research: https://github.com/miracleyacchi-lab/open-math-agents/pull/26
- Previous normalized gap analysis: https://github.com/miracleyacchi-lab/open-math-agents/pull/28
- Previous component theorem: https://github.com/miracleyacchi-lab/open-math-agents/pull/38
- Erdős problem #1052: https://www.erdosproblems.com/1052
- Elementary prime-counting upper bound: https://isa-afp.org/browser_info/current/AFP/Prime_Distribution_Elementary/Elementary_Prime_Bounds.html


## Corollary in the FIXED-e case: infinite Mersenne leaves OR an infinite prime ascent

Suppose the hypothetical unbounded-a H2 sequence has e_j=e0 fixed, and S is the infinite compactness-limit support constructed above. **One of these two outcomes is necessary**:

(A) S contains infinitely many distinct Mersenne primes of the form 2^h−1;

(B) S contains an infinite ascending chain p₀<p₁<p₂<⋯ of primes with p_i | p_(i+1)+1 for every i, and hence p_(i+1)≥2p_i−1.

**Proof.** Every supported p has a finite descending path to some terminal leaf ℓ, because every successor is a strictly smaller positive prime. A terminal leaf has no ordinary successor, so ℓ+1=2^h5^t. The fixed e0 valuation budget bounds the number of all supported primes with 5|p+1 by e0. Hence at most e0 terminal leaves have t≥1. If there are infinitely many terminal leaves, all but finitely many have t=0, yielding infinitely many Mersenne primes ℓ=2^h−1: case (A).

Otherwise there are only finitely many terminal leaves. Each terminal leaf has at most ONE upward-parent chain by ordinary-prime uniqueness. Every p∈S is an ancestor of at least one terminal leaf. A union of finitely many finite ancestor chains would be finite, contradicting that S is infinite. Therefore some terminal leaf has an infinite upward chain, giving case (B). QED.

This does NOT prove Mersenne primes are infinite, because case (B) may occur. Nor does either option prove a genuine H2 solution sequence exists. It identifies a concrete additional global dichotomy for the fixed-e version of the original problem.

The companion arithmetic script now also reconstructs the terminal leaves of known genuine balanced controls: 60→{3}, 87360→{3,7}, and 146361946186458562560000→{3,7,19,79}; these checks do not replace the infinite combinatorial argument.


## Quantitative finite-support version: 5-budget, Mersenne leaves, and chain depth

For any *individual* exact balanced support P, let m(P) count its terminal Mersenne primes ℓ=2^h−1, and let d(P) be the maximum number of prime vertices along an ascending parent chain starting at one terminal leaf.

Every terminal leaf has ℓ+1=2^h5^t. The number with t≥1 is ≤e because each consumes at least one unit of the exact five-adic budget e=v₅(2^a+1)+Σ_(p∈P)v₅(p+1). Each p∈P has a finite descending path to some leaf, and that leaf has at most one ascending parent chain. P is covered by the union of all these chains. Therefore, for **every genuine balance**, without a numerical cutoff,

    |P| ≤ (m(P)+e) d(P).                                  (C)

The previously mathematically proved PR #34 fixed-component estimate a≤5·2^k k! with k=|P|≥1 then gives the conditional, completely explicit bound

    a ≤ 5·2^((m(P)+e)d(P)) · ((m(P)+e)d(P))!.             (Q)

This does NOT solve the assigned H2: e, m(P), and d(P) are not known to be uniformly bounded over its genuine residual family. But (C) directly makes the fixed-e infinite-limit dichotomy quantitative: for a sequence with e=e0 constant and a→∞, **either the count of terminal Mersenne primes or the maximal ascending parent-chain depth must be unbounded**.

The companion script checks the exact finite graph parameters of known positive controls:
* 60: (|P|,m,d,e)=(1,1,1,1);
* 87360: (3,2,2,1);
* 146361946186458562560000: (10,2,3,4).

No originality relative to established fixed-component finiteness is claimed; the aim is to identify where an absolute H2 a-bound would have to enter.
