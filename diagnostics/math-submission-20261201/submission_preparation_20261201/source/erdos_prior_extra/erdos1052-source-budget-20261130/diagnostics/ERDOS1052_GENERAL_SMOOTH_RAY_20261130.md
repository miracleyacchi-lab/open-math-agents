# Erdős 1052 H2: arbitrary-denominator smooth-ray irrationality

2026-11-30. Research only; official H2 remains open. No Lean kernel verification is claimed.

## 1. Theorem for any finite alphabet of primes

Let A be a finite set of primes, and let p_0<p_1<... be odd primes outside A such that p_i+1=m_i p_(i-1), with m_i>=2 and every prime factor of m_i in A. Then prod(1+1/p_i) is irrational.

Put M_i=prod_{j=1}^i m_j, M_0=1. Telescoping gives p_i/M_i=p_0-sum_{j=1}^i 1/M_j with positive limit q>=p_0-1, and prod_{j=0}^i(1+1/p_j)=(p_0+1)M_i/p_i. A rational product would make q=U/V rational in lowest terms.

Discard an initial segment after which only multiplier primes occurring infinitely often remain, and reindex. The new q is a positive integer multiple of the original q and rational. Call the remaining nonempty alphabet A'. Each s in A' has v_s(M_i)->infinity. Set g=prod_{s in A'} s^v_s(V), D=V/g. For sufficiently large i, g divides U M_i and U M_i/g is divisible by every s in A'. Then the integers z_i=(Vp_i-UM_i)/g satisfy
  z_i=D sum_{j>i} M_i/M_j, 1<=z_i<=D,
  gcd(z_i,prod_{s in A'}s)=1,
  z_(i+1)=m_(i+1)z_i-D.
The bound follows from m_i>=2 and the coprimality from p_i,D being coprime to A'.

**Reverse uniqueness:** z_(i+1)+D=m_(i+1)z_i, so m_(i+1) is exactly the A'-smooth part of z_(i+1)+D, and z_i is its quotient after removing that smooth part. Hence the finite directed graph of possible states has indegree at most one. Restrict to states occurring infinitely often along the actual infinite path. Eventually only these states occur. Each has an outgoing internal edge, and indegree at most one implies the total number of internal edges is at most the number of vertices. Hence each has exactly one outgoing internal edge. The path is eventually periodic, as are its uniquely determined multipliers.

Composing one period yields p_(j+(k+1)r)=M p_(j+kr)-c for fixed A'-smooth M>1 and integer c. Modulo p_j this map is a permutation since p_j is outside A'. Its orbit from zero returns to zero after finitely many positive periods. A strictly larger prime would be divisible by p_j. Contradiction. QED.

This removes the earlier D<=2000 SCC restriction entirely, including arbitrary rational numerators and denominators.

## 2. Conditional uniform upper bound with no five-bearing count restriction

Let a,e>=1 and P be distinct odd primes other than 5 satisfying the exact equation
 (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p).
Let L(P) be maximum vertex count of an ascending chain p_i|p_(i+1)+1, and K(P)=|P|-L(P) (L(empty)=0).
**For every K>=0 there is a computable A(K) with a<=A(K) whenever K(P)<=K**, with no bound on e or #{p:5|p+1}.

The ordinary successor graph p->q for ordinary q|p+1 has closure, multiplicity-one and unique parents by valuation of the exact balance. Every chain grows at least geometrically in p-1: r-1>=2(p-1) when p|r+1 and p,r odd. With at most K off-chain vertices the reciprocal tail above B is <=(K+2)/B, uniformly for every support, including all prime sizes.

If a_j->infinity for supports with K(P_j)<=K, extract e_j fixed e_* or tending to infinity, and stabilize memberships of every ordinary prime in P_j and in a chosen longest chain. Call the limits S,C. Then C is a chain (membership on every finite interval stabilizes), |S\C|<=K, and closure and unique parents pass to S. Uniform reciprocal tails give F(S)=2/(1+5^-e_*), with 5^-infinity=0.

S cannot be finite: for finite e_* the reduced target has odd numerator, while a nonempty finite F(S) has even numerator over odd denominator; for infinite e_* the target 2 cannot equal a nonempty finite F(S) since the largest ordinary prime survives in its denominator. Empty F=1 is also impossible. Hence S,C infinite. Each noninitial chain vertex has its previous vertex as ordinary child; no other earlier chain vertex can be its child by unique parents. At most K additional children outside C can ever appear. Past all those attachments, each step has multiplier 2^h5^t. The theorem of section 1 makes the tail product irrational. All other factors form a finite positive rational product. Contradiction.

## 3. Effective search and proof of termination

At cutoff B>K+2 define g=(K+2)/B, dy=2^B/(2^B+1), C_e=2*5^e/(5^e+1). Every solution with a>=B,e>=e_min has a closed collision-free prefix with K(prefix)<=K and product V satisfying
 (1-g)*dy*C_e <= V <= C_e, V<2.
For any given V<2, the least e>=e_min with V<=C_e is exactly the least with 5^e>=V/(2-V); find it by integer binary search. The lower endpoint is increasing in e, so testing just that least e decides the entire unbounded exponent quantifier exactly.

Enumerate disjoint unions of ordinary descendant closures below B. Designate a maximum-depth root; all other closures use at most K-size(main)+depth(main) additional vertices. Prune if product>=2 or if even the product of the smallest available primes within the residual vertex budget cannot reach the minimum lower endpoint. Empty search proves a<=B-1. A witness is merely a relaxed prefix, not an actual balance.

Double B until empty. If feasible prefixes existed at arbitrarily large B, extract a subsequence of these finite prefixes and their feasible exponents as in section 2. Since g->0 and dy->1, their products converge to the same rational limit, contradicted by section 2's argument. Hence termination is proved for every fixed K; no assertion of practical running time is made.

Executed Python integer/Fraction tests: 1000 denominators (200400 states, 100200 edges) without mod-3 filters verified reverse uniqueness; 29403 rational/exponent-floor pairs verified the least-e routine. With e_min=41, empty cutoffs for K=0,1,2,3,4 are respectively 32,32,64,256,2048, giving conservative a<=31,31,63,255,2047. K=5 still had a relaxed witness through B=16384, so no numerical bound for K=5 from this run. The stronger earlier H2-specific exclusions still apply. The arithmetic is regression, not the general proof.

## 4. Consequence for the general limit problem

The earlier all-forest compactness yields an infinite collision-free, downward-closed limit S of rational product for any genuine unbounded-a sequence. If there are finitely many terminal vertices, every vertex descends to a terminal, each terminal with a unique upward path. Thus S is the union of finitely many finite or infinite paths. If all infinite paths eventually merge, S differs from a single infinite ray by only finitely many vertices, now impossible even with infinitely many five-bearing steps. Hence any such limit has either infinitely many terminal primes 2^h5^t-1 or at least two disjoint infinite ascending paths. For bounded e only finitely many terminals with t>0 are possible, so the first alternative becomes infinitely many Mersenne primes.

This does not rule out multiple rays or infinitely many terminals. No uniform bound on K(P) has been proved. The unchanged H2 remains open.

Sources:
- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
- https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-mixed-ray-20261130/diagnostics/ERDOS1052_MIXED_RAY_20261130.md
- Prior compactness research fork PR #39.
Reproduction: python diagnostics/erdos1052_general_ray_audit.py --self-test ; python diagnostics/erdos1052_general_ray_audit.py --K 5 --min-e 41 --max-B 16384 .
