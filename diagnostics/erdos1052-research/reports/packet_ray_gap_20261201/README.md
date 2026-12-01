# Erdős 1052 — uniform one-leaf product gaps and the five-source two-leaf residual

2026-12-01 JST. Research only. Original H2 target unchanged:
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Status M (mathematical proof) + C (exhaustively checked finite certificates); no new Lean kernel acceptance.

## 1. Synchronization and scope

The common ledger was requested at the beginning and end of this turn, but the GitHub Contents API returned HTTP 429. The latest commit and branch searches and upstream PR retrieval also failed. No current SHA or upstream merge status was newly verified. Separate conversation retrieval reports a new arbitrary-integer-multiplier prime-ray irrationality package (7 modules, 32 audited declarations), a finite endpoint bound, and an R2 reduction still awaiting submission. We do not add these reported counts to the old 293 or claim to have obtained the latest code/logs. The exact-balance assumptions, source partition, and earlier results are those in the previously retrieved ledger and local paired_packet_growth_20261201 package. This investigation combines the ray approach with the cyclotomic grouping approach; possible overlap with newer unindexed research remains unchecked. No assignment, beat, note, lease, or official submission action.

## 2. Exact model

Let a,e>=1 and let P be a finite set of distinct primes other than 2,5. Assume

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.   (E)

Every ordinary prime occurs exactly once among the factors on the left, because it occurs once on the right. Hence each prime has a unique supplier: one of the sources or a vertex p whose successor p+1 it divides. Each ordinary child is smaller than its parent. This gives the complete finite forest and the disjoint source forests D2,D5. Any coprime partition of the ordinary source factors (allowing repeated factors 2 or 5 only) gives disjoint descendant packets. If a packet source factor is Q and its support S, cancellation gives

    F(S)=prod_S(p+1)/p=2^H 5^W/Q,
    H=v2(Q)+sum_S v2(p+1), W=v5(Q)+sum_S v5(p+1).

The global budgets are sum_P v2(p+1)=a and v5(2^a+1)+sum_P v5(p+1)=e. In particular F(P)<2. For odd e, 3 is supplied by 5^e+1, so it is not in D2. No other ordinary prime p=2 mod3 can occur, because it would supply 3 a second time. Thus all D2 primes and all non-base residual primes of the odd-e five-source case are 1 mod3. F(D2)<3/2. Previously checked odd-e parity gives a=2s, s odd.

## 3. One-leaf uniform gap, no maximum prime assumption

A finite complete forest with exactly one leaf is a single unary chain, from a leaf l=2^h5^t-1 (h>=1,t>=0) to its root. The upward parent of p on this chain has q+1=M p, M=2^h5^t, h>=1,t>=0. For a finite chain starting at p, its product including p is <=(p+1)/(p-1); the product of ancestors excluding p is <=p/(p-1). Proof by induction uses q>=2p-1 and (q+1)/(q-1)<=p/(p-1). These bounds cover arbitrarily large later primes and arbitrary chain length.

For a rational target T>1 whose reduced denominator is divisible by 2 or 5, every finite ordinary-prime product F differs from T (its denominator is coprime to 10). Construct a finite certificate tree as follows:

* Empty forest has gap T-1. A leaf p above c=floor(1+2/(T-1)) has entire chain product <=(c+2)/c<T. Enumerate all permitted prime leaves <=c via all pairs h,t with 2^h5^t<=c+1.
* At a chain prefix ending at p with product F, put U=F*p/(p-1). If F>T, every extension stays above by at least F-T. If U<T, every extension stays below by at least T-U. Otherwise F<T<=U, and stopping at p gives gap T-F.
* For a prefix in the last case, put c=floor(1+2F/(T-F)). Any first new parent q>c has total extended product <=F*(c+2)/c<T, giving a positive gap. Enumerate every allowed smooth M with Mp-1<=c, and recurse on prime parents.

If this tree is finite, the minimum of the displayed positive rational gaps is a certified uniform gap gamma for ALL finite unary chains and the empty forest; nothing is assumed about primes beyond the cutoffs. In the residual calculation only the lower-side gap for F<T is needed: prefixes F>T can be discarded without charging F-T. The verifier checks full coverage of every leaf and every child in every retained tree, plus all omitted tails and gap inequalities. It independently uses a prime sieve to sqrt(maximum tested integer) and exact trial division; no probable-prime claim is used.

For general fixed T, termination also follows from the separate-chat irrationality theorem: an infinite finitely branching certificate tree would have an infinite ray (König), with F<T<=F*p/(p-1) at each step, p increasing. Its product would converge to rational T, a contradiction. The finite certificates here do not require trust in that theorem: the trees actually terminate and the verifier checks every node. For completeness the arithmetic reason for the arbitrary-multiplier theorem is as follows (reused, not claimed new). In a prime chain p_i=m_i p_(i-1)-1 let A_i=prod_{j<=i}m_j. If lim p_i/A_i=C/D rational, d_i=Dp_i-CA_i is a positive integer <=D, and d_i=m_i d_(i-1)-D, hence m_i<=2D. Let S be the finite set of primes recurring in the multiplier sequence. Eventually all multipliers have support in S; for every r in S, v_r(A_i)>v_r(D) and p_i>r, so v_r(d_i)=v_r(D). For a late edge, m_i is uniquely determined as the S-part of d_i+D divided by the S-part of D. Its predecessor d_(i-1) is then unique. The recurrent states of the finite deficit graph have indegree 1 and outdegree at least 1, hence outdegree 1 on that recurrent subgraph. The infinite path is eventually periodic. The periodic affine map modulo a sufficiently late starting prime p_i (larger than all multipliers) is invertible; its orbit of zero returns, forcing a later larger prime divisible by p_i. Thus a rational limit is impossible. The Euler product equals a nonzero rational factor divided by this limit. This also verifies the mathematical input, without claiming a new formal audit of the other chat's files.

## 4. General paired packets: joint leaf/budget lower bounds

For odd u, B>=2, Q_d=Phi_(2d)(B), and u=q^m u0 with q odd prime, q not dividing u0, group d q^j for j=0..m, d|u0. The previously derived identity is

    Q_group=Phi_(2d)(B^(q^m)),
    R=Q_group/B^(q^m phi(d)), x=B^(q^m d/rad(d)).

The Mobius product after normalization is (1+1/x)^epsilon times factors with exponents l odd >=3, epsilon=mu(rad(d)). Their increments sum to at most 1/[x(x^2-1)]. Bounding each inverse by 1-z and products by 1-sum z gives 1-1/x<R<x/(x-1), and sign(R-1)=epsilon. In the binary odd-e case B=4, u=s; groups contain both signs because d,dq occur, and a positive-sign packet cannot have W=0: then F=2^z/R>=1 forces 2^z>=2, contradicting F(D2)<3/2 since R<4/3. So each group costs W>=1. For five source e=b v, b in {1,2,4}, B=5^b, u=v; each cyclotomic factor has at least one ordinary prime root (for d=1 explicit base roots; for d>1 Q is odd, >1 and coprime to 5), so the summed H cost per group is >=m+1>=2.

Write F=N/R, N=p^w b0^z, with (p,b0)=(5,2) for binary, (2,5) for five. Here w is the group cost and z integral; Tmax=3/2 or 2 respectively, and F<Tmax. Let T=p^w/b0^floor(log_b0 p^w) be in (1,b0). All candidates other than T are <=T/b0 or >=b0. If x>=1/(1-T/b0) and x>=b0/(b0-Tmax), these are impossible, since R>1-1/x and F>N(1-1/x). Then N=T. If T>Tmax, x>=T/(T-Tmax) excludes the group entirely. If T<Tmax, the finite tree gives gap gamma for at-most-one-leaf supports, but |F-T|<T/(x-1). Taking x-1>=T/gamma excludes them. For binary use only ordinary primes 1 mod3; for five use all ordinary primes. The target denominator for T<Tmax is positive power of 2 or 5, respectively (five cost w>=2). The case T=Tmax is arithmetically impossible in the prescribed costs.

Exact verification covers every integer w=1..1024 on binary and w=2..1024 on five, with no incomplete row. Sufficient q^m thresholds are 22 and 18 respectively, using x>=4^(q^m) and x>=5^(q^m). Thus for any odd e, any q^m||s=a/2 with q^m>=23, writing N=tau(s/q^m),

    X >= N + 1024 max(0,2N-L2).

For either parity of e in H2, any q^m||v=e/b with q^m>=19, N=tau(v/q^m),

    Y+1 >= 2N + 1023 max(0,2N-L5).

Reason: each group costs at least 1 or 2, has at least one leaf (empty groups ruled out for the five side by roots; for binary, a positive-sign packet in a group cannot have no ordinary roots unless the group is purely 5; with q^m>=23 the group source integer exceeds 5^2 while total v5(2^a+1)<=2 under (E), an existing proved cap). Each cheap group (w<=1024) has >=2 leaves; at least max(0,2N-L_i) groups therefore have cost>=1025. The binary cap on v5(2^a+1) is needed only for the one-leaf baseline for expensive groups. Alternatively the above binary inequality is valid directly if each group has an ordinary root. In the original H2 the cap and parity lemma are established. The bounds are necessary, not upper bounds on a,e. For bounded total transfer and large prime-power factor they force at least twice the number of groups in leaves.

## 5. Direct L5=2 residual theorem (main result)

Assume original H2, in particular e>=41 and 8 not dividing e, so e=b v, b in {1,2,4}, v odd >=11. The ordinary source factors in the cyclotomic factorization supply at least tau(v) distinct leaves (each nontrivial odd factor >1 and coprime to 5 contains an ordinary prime, and the base packet has an ordinary root). Consequently L5=2 forces v=q an odd prime. Put B=5^b. The base packet B+1 gives exactly the known full tree:

    b=1: 3;                         F0=4/3,    h0=2
    b=2: 13 -> 7;                   F0=16/13,  h0=4
    b=4: 313 -> 157 -> 79;          F0=320/313,h0=6

These follow from 6=2*3, 26=2*13, 626=2*313 and the exact successor factorizations. Each base packet has one leaf. The other packet Q=(B^q+1)/(B+1) is odd, coprime to 5, and nontrivial. Unique supply gives exactly one remaining leaf; its complete support is one unary prime chain (in particular Q itself must be prime). Put H=sum_res v2(p+1)>=1, W=sum_res v5(p+1)>=0. Then

    F_res=2^H5^W/Q = T/(1+B^-q),
    T=(B+1) 2^H 5^(W-bq),
    1<=F_res<Tmax=2/F0.

Since q>=3 and B>=5, 1<T<5, so T is the unique normalized grid value obtained from (B+1)2^H by dividing by the appropriate power of 5. There is no unresolved choice of W. T!=Tmax: equality would give a positive power of 2 equal to a power of 5 after cancellation, as F0=2^(h0+1)/(B+1) and H+h0>=3. If T>Tmax, B^q>=Tmax/(T-Tmax) contradicts the displayed strict inequality. If T<Tmax, the reduced denominator is a positive power of 5, so the one-sided gap certificate applies. It checks all ordinary prime leaves and chains avoiding the base packet, plus p=1 mod3 when b=1. Since T-F_res=T/(B^q+1)<T/B^q, B^q>=T/gamma is impossible.

For all H=1..4096 and all three b, exact finite certificates give sufficient q thresholds 19,9,7, respectively. The original e>=41 gives q>=41,21,11 respectively, so every case with H<=4096 is excluded. Therefore under the original H2:

    L5=2 => H>=4097.

The total 2-adic budget gives a>=H+h0, so a>=4099,4101,4103 by b. Further, 2^H<=2^H5^W=F_res Q<Tmax*(5^e+1)/(5^b+1). For H>=4097, exact integer comparisons give e>=1766,1767,1769. Since e=b*q with q odd prime, trial division gives respectively e>=1777,1774,1772 (before additional H2 exclusions).

Thus for the original H2, L5=2 implies a>=4099 and e>=1772. Equivalently, if a<=4098 OR e<=1771, L5>=3 (L5>=2 already known). With existing L2>=3, Ltotal>=6 in that range. The unrestricted L5>=3 and absolute a bound remain OPEN. These certificates handle arbitrary q and arbitrary prime sizes within the stated H range; the residual conclusion is not just a bounded factorization search over e. No claim that a/e meeting these lower bounds yields a solution.

## 6. Executed verification, provenance and reproduction

Commands (Python 3, standard library only):

    python audit.py --max-w 1024 --source both > both1024.json
    python residual.py --max-h 4096 > residual4096.json
    python verify.py both1024.json residual4096.json > verification.json

The independent verifier reports INDEPENDENT_COMPLETE_TREE_CERTIFICATES_ACCEPTED: 2,047 paired rows, 2,819 tree nodes; 12,288 residual rows, 11,779 nodes; every row complete. Largest verified cutoff 1,004,679,302, but this is NOT a maximum prime assumption. Every omitted larger candidate is covered by its rational tail bound. The independent verification was rerun after simplifying the sieve coverage guard, byte-identical result. No prior 69 conditional branches were re-explored. Lean/lake not present in this environment; the 4 local arithmetic theorem candidates are uncompiled, with no new checked count or axiom audit. The full proof uses the previous ExactBalance/forest facts and the checked finite certificates, not a formal Lean lifting. Any historical novelty and overlap with the latest inaccessible ledger remain to be checked.

GitHub: current read attempts rate-limited. No old blob will be overwritten. Preserve all pending ledger entries from the preceding package. See LEDGER_PENDING.md and SHA256SUMS. Future work: extend the residual H range or, more importantly, bound H unconditionally for L5=2 and link the group leaf/budget lower bound to the opposite source. Merely increasing the finite bound does not solve H2.
