# Erdős 1052 — packet charge-orbit cap and unrestricted-height pure smooth exclusion
2026-12-02 JST. M/C/O; original H2 remains open. Starting ledger 712acf203d3d0911fb9752bed7880e770dab355e; index 9f2b67a992aa5ffe9f874c499fa78db58c0702fc; parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8; prior pure-tree 4a05d7f056d4377c27312e4773d3aafd8aa6357b. Existing X>=21 and divisor-chain caps reused, not recounted.

## M1. Exact five-source packet multiplicity cap
In positive exact balance, ordinary primes (excluding 2,5) have unique supply. Write e=b*u, b=1,2,4, u odd. Base complete component 3, 13->7, or 313->157->79 has product F0=4/3,16/13,320/313, respectively. For every odd prime q and j<=v_q(u), Q_j=(5^(b*q^j)+1)/(5^(b*q^(j-1))+1) is odd, squarefree and 5-free under exact balance. Its complete forest is disjoint from all other packets and base. Set d_j=b*(q-1)*q^(j-1), alpha=log2(5), x_j=log2(1+5^(-b*q^(j-1))), H_j=sum h, T_j=sum t in packet, h=v2(p+1),t=v5(p+1). Exact telescoping:
    F_j=2^H_j*5^T_j/Q_j,
    log2 Q_j=d_j*alpha-x_j+x_(j+1),
    delta_j=log2 F_j=H_j+alpha*T_j-d_j*alpha+x_j-x_(j+1)>0.
sum delta_j<log2(2/F0).

If T_j=0 then H_j=ceil(log2 Q_j). Let gamma_j=ceil(log2 Q_j)-log2 Q_j in (0,1). For fixed b,q, sum gamma_j diverges: convergence would give ceil(log2 Q_j)-d_j*alpha->0, hence the integer difference ceil(log2 Q_(j+1))-q*ceil(log2 Q_j)->0 and eventually zero. Thus ceil(log2 Q_j)/d_j eventually constant rational with irrational limit alpha, contradiction. If at most M q-power packets are nonpure, the sum of the smallest N-M certified gamma lower bounds cannot reach log2(2/F0). Divergence proves an effective uniform v_q(u) cap for fixed b,q,M, independent of other prime factors, charge heights, h, depth and branching.

## M2. Finitely many distinct charges (not necessarily bounded values)
If the T_j take at most m distinct values, set theta_j=d_j*alpha mod1. Circular distance to alpha*T_j mod1 is <=delta_j+x_j-x_(j+1). Sum distances<1 because (2/F0)*(1+5^-b)=9/5,169/100,97969/50000<2.
The orbit theta_(j+1)=q theta_j mod1 of an irrational theta_1 has infinitely many accumulation points. If the limit set L were finite, the expanding map would permute L (each limit point has a predecessor by subsequences). Choose epsilon so q*epsilon<1/2 and (q+1)*epsilon less than the separation of distinct L points, or any sufficiently small epsilon if singleton. Eventually all orbit points are epsilon-close to L. The nearest L point must map to the next nearest point. Distances then multiply by q exactly, so to stay bounded they must vanish, placing an irrational point on a rational periodic orbit, contradiction. Choose m+1 distinct accumulation points, a positive rational separation below their pairwise distances, and sufficiently many disjoint groups of m+1 indices approximating them. In each group, two points assigned to the same one of m centers have combined distance >= separation. Enough groups contradict total distance <1. Existence ensures an effective finite search for separated groups for every fixed b,q,m. No density assumption. No cap on charge magnitudes, number of mixed packets, h or depth. This proves fixed-q multiplicity boundedness, not an unconditional bound on e.

## M/C3. Complete pure smooth branch, without h bound
Assume e=4u,u odd, 3 absent from D5 (in particular 4|a), all D5 outside base 313->157->79 pure (X=e-1), and all prime factors of u<=97. No height, h, depth, branching or leaf-count bound.
In a 3-free pure forest, p=1 mod3 and h odd. Leaves are 2^h-1 prime, h>=3 odd. Partition into upward paths by choosing one child at every internal vertex. Each step q>=2p-1 implies (q+1)/q<=p/(p-1)*(q-1)/q, so path product <=(leaf+1)/(leaf-1). Distinct leaves have distinct h. Separate h=3,5 and sum all odd h>=7: sum 2^(1-h)=1/48. Hence full pure forest product <=(4/3)*(16/15)/(1-1/48)=1024/705<2^(27/50).
For each q|u, Q=(5^(4q)+1)/626 must have packet ratio exactly 2^ceil(log2 Q)/Q. Of all 24 odd primes <=97, q=3,5,7 excluded by H2's d=12,20,28; exact ratio comparison excludes 13,19,23,29,37,43,47,61,71,79,89. Remaining ten have forced chains: first integer divides Q, subsequent integers divide previous prime+1; all entries before last are proved prime, last odd 5-free and 2 mod3, so supplies an ordinary 2 mod3 prime and thus 3 in D5.
    11: Q_11 -> (Q_11+1)/2 -> 170398682912111
    17: 137
    31: Q_31 -> 1949
    41: 2953 -> 211 -> 53
    53: 24452081
    59: 1889
    67: Q_67 -> 83
    73: 38907833
    83: 2058554713 -> 4157
    97: 8761354357601
Recursive Pocklington witnesses for huge roots: F|n-1, F^2>n, prime factors of F proved recursively, for every prime r|F a witness z satisfies z^(n-1)=1 mod n and gcd(z^((n-1)/r)-1,n)=1. Every prime divisor p of n then has F|p-1 by multiplicative orders, so p>sqrt(n), proving primality. Small nodes by exhaustive trial division. 38 nodes, six Pocklington, 64 witness checks. SymPy discovery only. All q excluded, u=1, e=4, contradicting original e>=41. This closes the entire stated extra structural class without extending the previous h cutoffs; unrestricted smoothness/purity remain open.

## C and corollary for a
Locally executed audit.py, independent verify.py, pure_smooth_verify.py and summarize.py; all four JSONs reproduced byte-for-byte via RUN.sh. 72 (b,q) rows, 576 finite caps for M=0,1,2,4 and m=1,2,3,4, 2016 separated groups, 7776 circular gaps, 155 actual integer packet ceilings. Two independent dyadic logarithm interval computations. For P+(u)<=97 and at most four distinct charges per q-power chain, e<10^2031; all nonbase pure e<10^60 under the same prime support. Combining with existing divisor_chain_cap, if a=2s, s odd, Omega(s)>=R2(X), then a<=2*(6E+1)^E with E=10^2031 (Y<3X<=3e, R2(X)<=X). These are conditional results, not original H2. No Lean/lake available, new K=0, axiom audit not run.
Local full archive erdos1052_packet_orbit_20261202.zip SHA256 08e6a2d5b88d44accbd7b6873b66772ac266d940aa05c5b8989c1b94b68ae3d0. Full README SHA256 917380fc42c642f397372033fd401252aaca6b08dc7c10cacbf16149d7f924f7. This public report is a condensed version, not byte-identical. Local archive includes source code, certificate, JSON outputs, SHA256SUMS, RUN.sh. Publication of report does not imply full raw archive upload. Original H2 still open, especially unbounded largest prime of e or arbitrary many distinct charges, and fixed-e binary multi-path divergence. No assignment, lease, beat/note or official submission changes.
