# Erdős 1052 — small-leaf packing and logarithmic transfer complexity

2026-12-01 JST. Research only. Original target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Status M (paper proof), C (executed exact arithmetic); Lean candidate P, original H2 O. No unconditional exponent or leaf bound claimed.

## 0. Synchronization

Full current shared ledger Contents API returned HTTP429 at start. Commit endpoint succeeded for shared-ledger head `8a3201b9070bbc8e295bf13d97077ed24ef1b1a5`, whose section17 diff records R2 branch publication and then-pending submission/validation. Parent PR #42923 and commit 3fcc99e and revised branch-head retrieval timed out in this run. Separate-chat retrieval reported a later corrected R2 commit abbreviated `1a2101e`, exact local checker `accepted`, and upstream PR/CI still absent at that report. This is a report, not a newly retrieved checker log, and not a confirmed current upstream status. Separate-chat arbitrary-multiplier ray irrationality and endpoint bound (reported seven modules/32 declarations) were also reviewed. No duplicate checked count. The new proof does not require ray irrationality or R2 acceptance. Uses previous K05/K06 (complete unique supply), K25 (uniform tail), and previous local paired_packet_growth and packet_ray_gap reports. Possible overlap with inaccessible research not excluded. No change of assignment, no beat/note/official submission.

## 1. Arithmetic and graph model

Assume a,e>=1, finite set P of distinct ordinary primes (primes other than 2,5), and exact balance

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.

Every ordinary prime occurs precisely once on the left. Each has a unique supplier, either source or another vertex p with q|p+1. All ordinary children are smaller, producing the disjoint complete source forests D2,D5. A packet sourced by a factor Q has complete descendants S, F(S)=prod_S(p+1)/p, and F(S)=2^H5^W/Q where H=v2(Q)+sum_S v2(p+1), W=v5(Q)+sum_S v5(p+1). The budgets for binary packets sum in W to X<=e; for five packets sum in H to Y+1<=a+1. Any disjoint selection only consumes part of these budgets. F(P)<2; when e odd, known a=2s, s odd, and 3 belongs to D5, so F(D2)<3/2. We do not assume bounded L,K.

Write a=2^t u, u odd, B=2^(2^t) for binary; e=2^t u, B=5^(2^t) for five (use the corresponding t,u on each side). The factors Q_d=Phi_(2d)(B), d|u, partition the source. Their ordinary roots/descendants are disjoint by uniqueness, even if factors share 2 or 5. Costs and abundance multiply/add exactly.

## 2. Grouping many indices

For odd coprime d,g, iteration of the previous prime-power grouping identity gives

    prod_(c|g) Phi_(2dc)(B) = Phi_(2d)(B^g).

It holds also with non-squarefree d,g: group one prime power at a time using gcd and the Mobius identity. The normalized ratio R of this grouped source is

    R=Phi_(2d)(B^g)/B^(g phi(d)), x=B^(g d/rad(d)).

With sigma=mu(rad(d)), the normalized Mobius product has leading factor (1+1/x)^sigma and other increments at most S=1/[x(x^2-1)]. Thus

    (1+1/x)^sigma(1-S) <= R <= (1+1/x)^sigma/(1-S),
    1-1/x < R < x/(x-1), sign(R-1)=sigma.

Proof is the previous normalized product argument: sum all odd powers x^-j for j>=3 and use prod(1-z)>=1-sum z; S<1/x^2, (1+1/x)(1-S)>1 for x>=2. This is not a new claim about cyclotomic factors.

Let g>1 be a unitary divisor of u (gcd(g,u/g)=1) for the full grouping; d ranges over divisors of u/g. Or take g dividing rad(u), d|rad(u)/g, and use only squarefree packet indices. All groups are pairwise disjoint. Binary cost C=W and F=N/R, N=5^C 2^z, z integer; five cost C=H and N=2^C 5^z. Every five packet costs at least 1, since Q>1 and coprime to 5, either even or with an ordinary prime root. A group therefore costs >=tau(g).

Binary zero costs: each group contains a positive-sign constituent packet, as one can toggle inclusion of one prime dividing g. If group C=0 then that packet has W=0, R_d>1 and F=2^z/R_d>=1, hence z>=1. From the normalized upper bound with x>=2, R_d<=(3/2)/(1-1/6)=9/5. Therefore F>=10/9. Seven disjoint zero-cost groups would force F(P)>2 since 10^7>2*9^7. At most six zero-cost groups in all parity cases. When a is even the x>=4 bound gives F>3/2, so at most one zero-cost group. For odd e (a=2u), F(D2)<3/2 excludes every zero-cost group. This handles the even-e binary case without assuming its costs are all positive.

## 3. Small-leaf packing lemma (new)

Let p,b be 5,2 or 2,5. Suppose a group has 1<=C<=w, N=p^C b^z, 1-1/x<R<x/(x-1), F=N/R>=1. If x>=2(p^w+1), the previous exact gap lemma yields F>1+1/(2p^w): N<1 would force N<=p^w/(p^w+1)<R; N>1 implies N>=1+1/p^w, and divide by R<x/(x-1).

Use prior K25, for the entire exact forest P:

    F(P)-F(P intersect [1,2^m]) <= eps(m)=[4(m+1)^2+8]/2^m.

If all group leaves exceed 2^m, then every vertex of its complete support S does too (each vertex has a descending path to a leaf). Since S and the cutoff prefix are disjoint and factors>=1, F(P)-F(prefix)>=F(S)-1. Choose m with eps(m)<1/(2p^w). Thus some leaf l<=2^m belongs to the group. Every leaf satisfies l+1=2^h5^t with h>=1,t>=0. Since l is odd, l+1<=2^m (for m>=1), so h+2t<=m. The number of such pairs is floor((m+1)^2/4), including composite candidates. Distinct groups have distinct leaves, giving an injection (choose the least eligible leaf) from all qualifying positive cheap groups into this finite grid.

For binary take m=3w+12, five m=2w+10. At w=1 eps<1/(2p). The ratio eps(m+3)/eps(m)<1/5 for m>=15 (since [(m+4)/(m+1)]^2/8<= (19/16)^2/8<1/5); eps(m+2)/eps(m)<1/2 for m>=12. Hence all w>=1 satisfy the strict inequality. The grid cap is at most 64w^2 in both cases. **Positive cheap-group count <=64w^2**, provided x>=2(p^w+1) for each counted group, with zero-cost groups counted separately. No bound on group size or number of leaves is used.

## 4. Logarithmic cap via Matveev (new paper theorem, external input)

Use Matveev's lower bound for the nonzero multiplicative logarithmic expression in positive real algebraic numbers (the t=2,D=1 case). Primary source: E.M. Matveev, Izv. Math. 64 (2000), 1217–1269, DOI 10.1070/IM2000v064n06ABEH000314, https://www.mathnet.ru/eng/im314. Explicit multiplicative formulation: Theorem 2.1 of J. Number Theory paper DOI 10.1016/j.jnt.2020.05.005, and Theorem 2 of https://math.colgate.edu/~integers/n33/n33.pdf. The bound is log|Lambda| > -1.4*30^(t+3)*t^4.5*D^2*(1+log D)*(1+log B0)*prod A_i for Lambda=prod gamma_i^b_i-1, B0>=max|b_i| and A_i>=max(D*h(gamma_i),|log gamma_i|,0.16). For rationals 2,5 choose A_2=1,A_5=2. The coefficient is <2e9 using sqrt(2)<3/2; no claimed optimal constant. Matveev is used as an external mathematical theorem, NOT Lean-axiomatized.

Let C0=4000000000, v=ceil(log2(w+1)), s=C0(v+3), lambda=2^-s. If x>=2 then N=FR>1/2. When z<0, b^(-z)<2p^C<=2*5^w<2^(3w+1), hence |z|<3w+1. Multiplicative independence implies N!=1. If z>=0 then |N-1|>=1. Otherwise Matveev with B0=4(w+1) yields |N-1|>exp[-2e9(1+log B0)]>lambda: 1+log B0<v+3, log 2>1/2. This handles all exponents, not just a finite grid.

For x>=2^(s+2)=4/lambda, N<1 would imply N<1-lambda<R, impossible. Therefore F>(1+lambda)(1-lambda/4)>=1+lambda/2. Take m=2s+16: eps(m)<2^(-s-1)=lambda/2, since 2[4(2s+17)^2+8]<2^(s+16) at s=1 and the polynomial grows by a factor <2 per unit s. The same injection shows

    # {qualifying groups: 1<=C<=w} <= (s+9)^2
      = [4000000000*(ceil(log2(w+1))+3)+9]^2.

This is O((log w)^2), independent of source size and total group count, under the stated x threshold. Constant huge, no claim it beats practical finite computations. For arbitrary w this is stronger asymptotically than the elementary quadratic cap; threshold also changes, and is explicitly retained.

## 5. Consequences for arbitrary many prime divisors

For either source let k=omega(u)>=4. Put j=floor(log2(k+1)), r=ceil(k/j), let g be the product of the largest r distinct odd prime factors of u, and group only the squarefree divisors. Then r<k, r<=(k+1)/2, each chosen prime>=k+1 (distinct odd primes in increasing order), so g>=(k+1)^r>=2^k. N=2^(k-r) groups. For binary z0=6 in general (zero if odd e), for five z0=0. Put N+=max(0,N-z0); every group except at most z0 has positive cost. For any w whose threshold holds, sum of all budgets >=(w+1)*max(0,N+ - cap(w)). More precisely sum each layer #C>w, including baseline.

Elementary: choose w=floor(sqrt(N+/128)) when >=1. For sufficiently large k, g>=3w+2 ensures B^g>=2(p^w+1). Then cap<=N+/2, and cost >= (N_+/2)*(w+1). Thus e and a+1 respectively are Omega(2^(3(k-r)/2)). This is a stronger order than the old elementary Omega(k2^k) for r=o(k).

Matveev: define h=floor(sqrt(N+)/(2*C0))-3 (N+ denotes N_+), w=2^h-1, when h>=1. Then s=C0(h+3)<=sqrt(N+)/2, (s+9)^2<=N+/2 since sqrt(N+)>=8*C0. Also g>=2^k>=s+2. The threshold x>=2^(s+2) holds since B>=2. Consequently cost >=ceil(N+/2)*2^h. Since r/k->0, for sequences with k->infinity, the two necessary growth laws are

    log2(e) >= c * 2^((k_a-r_a)/2),
    log2(a+1) >= c * 2^((k_e-r_e)/2),

for an absolute c>0 and sufficiently large k_a=omega(oddpart(a)), k_e=omega(oddpart(e)); each statement uses its own k and r. Equivalently k_a <= (2+o(1))log2 log2 e, k_e <= (2+o(1))log2 log2(a+1) along sequences where the corresponding k tends to infinity. These asymptotics apply to all parity cases of exact balance. They are **lower bounds on the opposite exponent**, not an absolute upper bound. No inference that all fixed small k are impossible.

## 6. Multiplicity of a prime factor (new asymptotic use)

Binary odd-e, for any q>3 odd prime with q^m|u (not necessarily u a prime power), consider individual packets d=q^(j+1), 1<=j<=m-1, q^j=1 mod3. Their cores are c=q^j, negative sign. They have positive W by the previous forced-Mersenne-leaf theorem, whose needed proof is short: W=0 forces F=1/R between 1+1/(2x) and x/(x-1), x=4^c; all leaves Mersenne primes other than 3, so h>2c. If h=2c+1 absent all h>=2c+3 odd; Graham leaf bound using sum 2/2^h<=1/(3x) gives F<=1/(1-1/(3x))<1+1/(2x), contradiction. For c>1, c=1 mod3, 2c+1 is composite, so forced Mersenne prime impossible. At least floor((m-1)/2) eligible positive packets. For five source use all individual packets d=q^j, 1<=j<=m, each positive H, x>=5^(q^(j-1)), any odd q.

Let E be the number of eligible packets, proportional to m for m large. Choose h=floor(sqrt(E)/(4*C0))-3 and w=2^h-1 for h>=1. Then s<=sqrt(E)/4. Failure of x>=2^(s+2) removes only O(log m) early indices uniformly in q>=3. The qualifying cheap count is <=(s+9)^2<=E/8 for sufficiently large E. Thus at least E/2 packets cost >=2^h, and log2 X >=c' sqrt(m) for odd-e binary q>3, log2(Y+1)>=c' sqrt(m) for five any odd q. Consequently the multiplicity of each such q in the corresponding odd exponent is O((log e)^2) or O((log(a+1))^2), respectively. Constants uniform in q, possibly enormous. Does not assert a bound on the size of q. No unconditional statement about q=3 in binary even-e.

## 7. Practical exact grid refinement, executed

For cost 1<=C<=w compute T_C=p^C/b^floor(log_b p^C) by exact integer operations, 1<T_C<b. Then lambda_w=min_{1<=C<=w}(T_C-1,1-T_C/b)>0 bounds |p^C b^z-1| for all integral z. If x>=ceil(4/lambda_w), F>1+lambda_w/2 by the previous arithmetic. Choose least m with eps(m)<lambda_w/2. Enumerate all actual ordinary prime leaves l<=2^m, also requiring t<=w on binary or h<=w on five (each leaf's valuation part of group cost). Exclude l=3 on odd-e binary. This gives a much stronger finite cap than the relaxed grid. Combine with Bernoulli cap for product<2 (or <3/2 for odd e), and sum layers. For squarefree index groups choose each possible r=1..k-1 and the conservative g_min product of largest r among first k odd primes; compare B^g>=ceil(4/lambda_w) by exact ceil-log, not huge exponentiation. For five use baseline tau(g)=2^r. For binary use baseline N-z0. For prime powers use only eligible positive packets in section6 and charge each layer when x threshold holds.

Commands: `python audit.py > result.json; python independent.py result.json; python audit.py > result_repeat.json; cmp result.json result_repeat.json`. Independent implementation uses exact binary search in powers, independently reconstructs every gap and smallest m, sieves all trial divisors, enumerates the grid by h+2t<=m, recomputes every layer count. No dependence on probable-prime tests, floating point, or prior code output. Actual results: 8192 grid rows (4096 each side), 57 squarefree-group optimum tables (k=2..20, three parity/source variants), 16 prime-power tables, 1500 integer regression inequalities, 28 grouping identities and normalized bounds. Trial divisor sieve limit 11585. Max m=27 binary,25 five. Repeat byte-identical; `INDEPENDENT_LEAF_PACKING_ACCEPTED`.

At w=4096, binary x>=62773 suffices and max cutoff 2^27; at most 35 positive cheap groups, or 34 for odd e. Five x>=24556 and cutoff 2^25; at most 34 positive cheap groups. These are bounds on all qualifying groups, not a finite maximum vertex assumption. At odd-e binary k=8,9,10,12,16 the new exact layer bounds on X are 393100,917516,1966348,8259340,134119180; previous local numerical bounds for k=8,9,10 were 10122,28810,86762 (different chosen layer caps; can take maximum). Five k=10 implies Y+1>=1967608. For q=7,m=1000 eligible binary packet subset requires X>=3958133 (does not charge d=1), five Y+1>=3962847. Values merely necessary; actual existence not inferred. See JSON for all cases.

## 8. Lean, publication and outstanding questions

Lean/lake/pinned Mathlib unavailable (PATH and common installation directories checked). File Erdos1052LeafPacking.lean is a candidate for finite-injection and arithmetic kernels, not a kernel-accepted proof. The Matveev theorem is not added as a Lean axiom; full forest lifting and all-exponent asymptotic results remain paper proof. No new verified declaration count or axiom audit. All original constraints/ID preserved.

New upper bound on the count of inexpensive groups, not on total L,K. The hardest small-k cases (notably L5=2 => oddpart(e) prime) are unchanged; the new method does not bound their exponents unconditionally. It does sharpen the necessary structure of any escaping sequence and gives a new explicit link from source factor complexity to opposite transfer cost. Follow-up should target fixed-small-k escaping large-prime factors or use the small-leaf injection with other source forced occupancy, not merely enlarge the grid range. Original H2 and R2 child hypotheses open.
