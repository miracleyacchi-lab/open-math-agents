# Erdős 1052 H2 — all-denominator smooth-ray irrationality and effective off-ray bound

2026-11-30 (JST). Research only. The official H2 remains open. No Lean kernel acceptance or upstream proof submission is claimed.

## 1. Main theorem: arbitrary finite smooth alphabet

Let A be a nonempty finite set of primes. Suppose p_0<p_1<... are odd primes outside A and

    p_i+1 = m_i p_(i-1),    i>=1,

where each m_i>=2 has all prime factors in A. Then the convergent infinite product

    F = prod_(i>=0)(1+1/p_i)

is irrational. No upper bound on a hypothetical denominator, and no bound on how often each multiplier prime occurs, is needed.

**Proof.** Write M_0=1, M_i=prod_(j=1)^i m_j. Dividing the recurrence by M_i and telescoping gives

    p_i/M_i = p_0 - sum_(j=1)^i 1/M_j,
    q = lim p_i/M_i >= p_0-1 > 0,
    prod_(j=0)^i (1+1/p_j) = (p_0+1) M_i/p_i.

Thus rational F would imply rational q=U/V>0 in lowest terms. Discard a finite initial segment so that every multiplier prime still appearing occurs infinitely many times. Reindex the chain and its multiplier products; the new normalized limit is a positive integer multiple of the old q, hence still rational. Write A' for this active alphabet. It is nonempty because infinitely many multipliers remain, each >=2, and A is finite. For each s in A', v_s(M_i) tends to infinity. Put g=prod_(s in A') s^v_s(V), D=V/g. For all sufficiently large i, g divides U M_i and each s in A' divides U M_i/g (choose v_s(M_i)>v_s(V)). The integers

    z_i = (V p_i - U M_i)/g = D p_i - U M_i/g

satisfy

    z_i = D sum_(j>i) M_i/M_j,
    1<=z_i<=D,
    gcd(z_i, prod_(s in A') s)=1,
    z_(i+1) = m_(i+1) z_i - D.

The bound follows because M_j/M_i>=2^(j-i), and coprimality follows from D and p_i both being prime to A', while U M_i/g is divisible by every prime in A'. These conclusions do not need any assumption on the prime factors of U or V.

**Key reverse uniqueness.** The equation z_(i+1)+D=m_(i+1)z_i and coprimality of z_i to A' force

    m_(i+1) = prod_(s in A') s^v_s(z_(i+1)+D),
    z_i = (z_(i+1)+D)/m_(i+1).

So every state has at most one incoming edge in the directed graph of states 1,...,D coprime to A'. The graph is finite. Take the states appearing infinitely often along the actual path. After some index only these states occur. Each of these states has an outgoing edge to another recurring state. The total number of internal edges is at most the number of vertices (indegree at most one). Hence every recurring state has exactly one outgoing internal edge. The path and the multipliers therefore become periodic.

A multiplier period gives p_(j+(k+1)r)=M p_(j+kr)-c for a fixed A'-smooth M>1 and fixed integer c. Modulo p_j, this affine transformation is a permutation, since p_j is outside A'. Its orbit starting from residue zero returns to zero after finitely many positive iterations. The corresponding prime is strictly larger than p_j and divisible by p_j, impossible. This proves irrationality. QED.

This replaces the previous finite SCC certificate (D<=2000) in full, even with non-smooth numerators, arbitrary denominator primes, and infinitely many 5-bearing steps. The earlier proof for pure dyadic multipliers is a special case. The finite checks in the accompanying script are regression checks only, not the proof for arbitrary D.

## 2. Uniform upper bound for any fixed number of off-ray primes

Let a,e>=1 and P be a finite set of distinct odd primes excluding 5 satisfying the unchanged balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.   (E)

Write F(P)=prod(1+1/p)=R(a,e)=2^(a+1)/(2^a+1)*5^e/(5^e+1). For a finite P let L(P) be the maximum vertex count of an ascending chain p_i|p_(i+1)+1 (L(empty)=0), K(P)=|P|-L(P).

**Theorem:** For every K>=0 there is a computable natural number A(K) such that every (E) with K(P)<=K satisfies a<=A(K), uniformly over e and all prime sizes. No bound on #{p:5|p+1} is assumed. In particular, for every K, any hypothetical unbounded-a sequence in H2 eventually has K(P)>K.

**Proof.** Every ordinary prime q!=2,5 occurs with exponent one in the entire left side of E if q is in P, and zero times otherwise. Therefore the downward graph p->q for ordinary q|p+1 has multiplicity-one, successor closure, and unique parents. Along an ascending chain r+1>=2p, hence r-1>=2(p-1). A support with K(P)<=K has at most K vertices outside a chosen longest chain. For every integer B>=3,

    sum_(p in P,p>B) 1/p <= (K+2)/B.

The chain tail is bounded by the geometric series in 1/(p-1), beginning at p>B; off-chain contributions total <=K/B. For g=(K+2)/B<1 and S=P intersect [3,B],

    F(S)<=F(P)<=F(S)/(1-g),

using prod(1+x)<=1/(1-sum x). No cutoff on the actual prime sizes is assumed.

Assume a_j tends to infinity for actual supports P_j with K(P_j)<=K. Take a subsequence on which e_j is fixed at e_* or tends to infinity (write 5^-infinity=0). By diagonal extraction stabilize membership of every ordinary prime in P_j and in its chosen longest chain C_j. Write S,C for the limits. Then C is an ascending chain: on any finite initial interval, its membership eventually agrees with that of C_j. In particular successive elements of C have the edge relation, and |S\C|<=K, because any K+1 fixed off-chain vertices would contradict the finite bound. Successor closure and unique parents pass to S. The uniform reciprocal tail implies convergence of products F(P_j)->F(S), since for each fixed cutoff the prefix eventually stabilizes, and the uniform tail bound tends to zero. Hence

    F(S) = 2/(1+5^-e_*).

This rational number cannot be the product for a finite S. For finite e_*, the reduced target 5^e_*/((5^e_*+1)/2) has odd numerator, whereas any nonempty finite F(S) has even numerator over odd denominator. For e_*=infinity the target is 2, whereas the largest ordinary prime in a nonempty finite S divides its reduced denominator (none of the factors p+1 can be divisible by that largest odd prime). In either case empty S has product 1, not the target. So S and C are infinite.

Each noninitial vertex on C has the preceding chain vertex as an ordinary child. No additional child can be on C: any earlier chain vertex other than that predecessor already has its unique parent. Every additional ordinary child outside C can occur at only one parent. There are at most K off-chain vertices. Thus beyond finitely many attachments, every chain vertex p_i has exactly one ordinary child p_(i-1), to exponent one, and p_i+1=2^h_i 5^t_i p_(i-1). By Section 1 its infinite tail product is irrational. Multiplying by the positive rational product of all remaining (finitely many) primes preserves irrationality, contradicting F(S). This proves the qualitative bound.

## 3. Effective algorithm (arbitrary e, no grouping error)

For any e_min>=1, search cutoffs B>K+2 doubling from a fixed initial B. For a genuine solution a>=B, e>=e_min and K(P)<=K, the prefix V=F(P intersect [3,B]) is a product of a closed forest with unique parents, K(prefix)<=K, and

    (1-(K+2)/B) * (2^B/(2^B+1)) * C_e <= V <= C_e,
    C_e=2*5^e/(5^e+1), V<2.

For a given rational V<2, there is a unique least e>=e_min with V<=C_e. It is computed exactly by binary search from 5^e>=V/(2-V). Since the lower endpoint is increasing in e, if that least e does not satisfy the lower inequality, no e does. Thus the unbounded e quantifier is decided exactly for every prefix; no numerical approximation and no upper bound on e is imposed.

Enumerate all eligible descendant closures below B using exact trial factorization. Every prefix is a disjoint union of the closures of its internal roots. Choose a maximum-depth root; the other roots' closures contribute at most K-(size of first closure)+(depth of first closure) vertices. Disjointness prevents repeated ordinary factors. Prune only if a product reaches 2, or if even multiplying by the smallest available primes up to the residual size budget cannot reach the minimum possible lower endpoint (at e_min). Any actual prefix satisfies these necessary conditions and is enumerated or safely pruned. Empty result proves a<=B-1. A witness is only a relaxed prefix, never a unitary-perfect number.

**Termination proof.** If feasible relaxed prefixes persisted at arbitrarily large B, choose one prefix and its least feasible e at each such cutoff. Those finite sets already satisfy closure, uniqueness, K<=K, and the uniform reciprocal-tail bound. Extract e and membership subsequences just as in Section 2. Since B->infinity, the displayed inequalities force the same rational limit 2/(1+5^-e_*). The same finite-set obstruction and smooth-ray irrationality give a contradiction. Thus the search eventually returns an empty result. This proves computability of A(K), not a bound on its running time. For A(K) valid over all e>=1 use e_min=1.

Executed exact regression (e_min=41, no M bound): K=0,1 give B=32, K=2 gives B=64, K=3 gives B=256, K=4 gives B=2048. These give conservative a<=31,31,63,255,2047 respectively; previously sharper H2-specific finite exclusions still apply. For K=5 a relaxed witness remained through B=16384, so no numerical upper bound for K=5 is claimed from this run. The new theorem establishes termination for every fixed K, not merely these five examples. The reverse-uniqueness audit checks 1000 denominators without mod-3 filters (200400 vertices, 100200 edges), and the least-e routine checks 29403 rational/exponent-floor pairs. Both are independent arithmetic regressions, not evidence substituted for the proof.

## 4. New general limit obstruction

The earlier all-forest tail lemma (research PR #39) yields an infinite successor-closed collision-free limit S, with a rational product, for every hypothetical unbounded-a sequence in H2 (after extraction). If S has only finitely many terminal vertices (vertices with no ordinary child), then every vertex descends to a terminal by strictly decreasing primes. Each terminal has a unique upward path, because each ordinary vertex has at most one parent. Thus S is the union of finitely many paths, each finite or infinite. If all infinite paths eventually merge, S differs from one infinite chain by finitely many vertices. Section 1 rules this out, even when infinitely many 5-bearing multipliers occur. Consequently every such limiting support must have either infinitely many terminal primes of the form 2^h5^t-1, or at least two disjoint infinite ascending paths. For bounded e, the 5-adic budget permits only finitely many terminals with t>0, so the first alternative becomes infinitely many Mersenne primes.

This eliminates the prior separate possibility of a single ray with infinitely many 5-bearing factors. It does not prove either remaining alternative impossible. In particular the product of two irrational ray factors could be rational; no general multiple-ray irrationality theorem is claimed. No uniform upper bound on K(P) in H2 has been obtained. The official H2 remains open.

## 5. Sources and reproduction

Original unchanged H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean

Previous single ray and mixed-base notes: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-single-ray-irrationality-20261130/diagnostics/ERDOS1052_SINGLE_RAY_IRRATIONALITY_20261130.md and https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-mixed-ray-20261130/diagnostics/ERDOS1052_MIXED_RAY_20261130.md

Reproduce arithmetic: `python erdos1052_general_ray_audit.py --self-test`; run `python erdos1052_general_ray_audit.py --K 5 --min-e 41 --max-B 16384` for the recorded incomplete numerical search. Use `--max-B 0` to remove the computational cutoff (may require enormous resources). The code imports the unchanged exact closure graph from `erdos1052_unbounded_five_prefix.py`. No Lean check was run; the mathematical proof and computation are explicitly distinct.
