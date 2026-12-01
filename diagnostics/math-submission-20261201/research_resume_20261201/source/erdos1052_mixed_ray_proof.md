# Erdős 1052 H2 — mixed-base prime rays and unconditional small off-ray-count exclusions

2026-11-30 (JST). Research-only. Original H2 remains unproved. No Lean kernel acceptance or upstream proof submission is claimed. The results below follow from the unchanged exact unitary-perfect balance and independently executable integer/rational certificates.

## 1. Setting

Let a,e be nonnegative integers, e>=41, 8 does not divide e, and P a finite set of distinct odd primes excluding 5. The exact equation is

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.   (E)

For a=0 the left has at least two factors of 2, whereas the right has only one; thus a>=1. The ordinary successor relation is p->q when q is an odd prime other than 5 dividing p+1. Equation E implies closure, exponent one for each ordinary successor, and at most one parent for each vertex. A prime dividing either source 2^a+1 or 5^e+1 has no supported parent. The graph is acyclic because children are strictly smaller than parents. Each p congruent to 2 mod 3 supplies 3; hence at most one such p exists.

Write F(P)=prod(1+1/p)=R(a,e), where R(a,e)=2^(a+1)/(2^a+1)*5^e/(5^e+1). Write L(P) for the maximum number of vertices in an ascending chain, and K(P)=|P|-L(P). No bound on the number of 5-bearing vertices is assumed in Section 2.

## 2. Exact exclusion of low K in the original H2 family

**Theorem A.** Every balance E with e>=41 and 8 not dividing e has a>=14 and K(P)>=6. More precisely, K(P)>=8 if e is odd or e is 4 mod 8. The proof uses no other congruence restrictions from H2.

First, the three cases e odd, e=2 mod 4, e=4 mod 8 force the source prime 3, 13, 313 respectively. Indeed 5^1=-1 mod 3, 5^2=-1 mod 13, 5^4=-1 mod 313, and the exponent is an odd multiple of the corresponding power 1,2,4. Each source prime has no ordinary parent.

For a=1,...,13 and each of these three source cases, factor 2^a+1, then close its ordinary prime factors together with the indicated 5-source under ordinary successors. A source collision or successor collision immediately contradicts E. Otherwise the resulting forced set S must be contained in P. The exact valuation equation is sum_(p in P) v2(p+1)=a, since v2(5^e+1)=1. If the sum on S exceeds a, no solution exists. If it equals a, then S=P, because every further ordinary prime costs at least one unit; the exact 5-budget e=v5(2^a+1)+sum_(p in S)v5(p+1) then contradicts e>=41. The independent trial-division audit exhausts all 39 cases: 12 source collisions, 19 successor collisions, 6 excessive 2-budgets, and 2 exact 5-budgets below 41. This establishes a>=14.

Next, for any B>K+2 and any support P with K(P)<=K, the entire reciprocal tail satisfies

    sum_(p in P,p>B) 1/p <= (K+2)/B = g.

Indeed at most K primes are outside a chosen longest chain; the large primes on the chain have p_next-1>=2(p-1), giving a geometric sum at most 2/B. For the prefix S=P intersect [3,B], this implies F(S)>= (1-g) R(a,e), by product(1+x)<=1/(1-sum x). Every actual prefix has F(S)<2, is downward closed, has unique parents, and satisfies K(S)<=K (intersect a longest full chain with the prefix). Also each source prime below B is a mandatory parentless vertex.

Enumerate all eligible descendant closures C(p) in increasing prime order by trial factoring p+1 (via a smallest-prime-factor table). Reject a root if any ordinary child has multiplicity>1, is ineligible, or its closure intersects another child closure. Every actual prefix is a disjoint union of closures of internal roots. Its maximum chain length equals the maximum closure depth. Choose a root of maximum depth, breaking ties by prime size. If its closure has size s and depth d, other trees may contain at most K-s+d vertices in total. Each mandatory source root must be one of those roots or the chosen main root. No assumptions are made on roots having parents larger than B. For all remaining eligible roots, exhaust all disjoint unions within the size budget. Prune when the current product times the product of the smallest available ordinary primes (up to the remaining budget, ignoring all other restrictions) is below the necessary lower bound (1-g)R(a0,41), or when the product already reaches 2. All decisions use exact Fraction arithmetic. Every actual candidate with a>=a0,e>=41 has a prefix in this enumeration, so an empty result excludes the entire structural class, not just primes below B.

Executed exact certificates (no five-bearing count restriction):

| K upper bound | cutoff B | a0 | mandatory source | examined | result |
|---:|---:|---:|---:|---:|---|
| 3 | 256 | 7 | none | 33 | empty |
| 4 | 8192 | 9 | none | 1575 | empty |
| 7 | 4096 | 14 | 3 | 71 | empty |
| 5 | 65536 | 14 | 13 | 34513 | empty |
| 7 | 16384 | 14 | 313 | 43490 | empty |

The last three, with a>=14 and the three exhaustive e-classes, prove Theorem A. The first two additionally give a<=6 if K<=3 and a<=8 if K<=4 for arbitrary e>=41 (without the 8 not dividing e hypothesis). These are uniform bounds with no M(P) restriction.

## 3. A finite-state obstruction for genuinely mixed-base infinite chains

Previous research proved irrationality of an infinite dyadic prime-chain product (only multipliers 2^h). Here we also allow multipliers 2^h 5^t, including infinitely many t>0.

Let an infinite chain of distinct increasing ordinary primes p_0,p_1,... satisfy

    p_i+1=m_i p_(i-1),  m_i=2^h_i 5^t_i,  h_i>=1, t_i>=0.

Assume p_i=1 mod 3 eventually, as is necessarily true in every successor-closed limit of the exact supports E. Put M_0=1, M_i=prod_(j=1)^i m_j. Telescoping yields p_i/M_i = p_0 - sum_(j=1)^i 1/M_j, a decreasing sequence with positive limit q. Indeed the sum is <=1 and p_0>=3. Suppose q=C/D with positive coprime integers C,D, C=2^u5^v and gcd(D,10)=1. Define

    z_i = D p_i - C M_i = D sum_(j>i) M_i/M_j.

Because m_j>=2, the tail lies in (0,1], so z_i is an integer with 1<=z_i<=D. For i>=1, it is odd and coprime to D. For sufficiently large i, z_i is not congruent to D modulo 3, because p_i=1 mod 3 and 3 does not divide C M_i. Also m_(i+1)=2 mod 3, equivalently h_(i+1)+t_(i+1) is odd. If infinitely many t_i>0, eventually 5 divides M_i, hence 5 does not divide z_i because p_i is an ordinary prime. Finally

    z_(i+1) = m_(i+1) z_i - D.

Thus all sufficiently late states in the infinitely-many-five case lie in the finite set

    Z(D)={z in [1,D]: z odd, gcd(z,D)=1, z != D mod 3, 5 does not divide z}.

Put a directed edge z->w precisely when w=2^h5^t z-D, h>=1,t>=0,h+t odd, and w in Z(D). The condition 1<=w<=D implies m<=2D, so enumeration of every edge is finite and exact. The multiplier on each edge is unique. If every strongly connected component has at most one outgoing edge per vertex staying inside the component, every infinite path eventually follows a periodic cycle (the finite condensation graph is acyclic). Then the sequence of multipliers is eventually periodic. Composing one period gives p_(j+(k+1)r)=M p_(j+kr)-c for fixed M=2^H5^T and integer c. Modulo p_j this is a permutation, since p_j is not 2 or 5. Starting at 0, the orbit returns to 0 after a positive number of periods. A strictly larger prime is therefore divisible by p_j, contradiction.

If only finitely many t_i>0, eventually m is a power of 2; the same remainder recurrence on the finite set 1..D is deterministic because at most one power of 2 can satisfy D<m z<=2D. It becomes periodic, giving the same contradiction. This also recovers the previous pure-dyadic result in the present smooth-numerator setting.

**Exact denominator certificate.** For every positive D<=2000 coprime to 10, the directed graph just defined has the no-internal-branching property. A standard-library iterative Kosaraju algorithm verified all 800 denominators, 202701 states, 121114 directed edges, and 56 cyclic strongly connected components. Thus for these denominators no infinite prime chain can have the above rational normalized limit, even when infinitely many multipliers have a 5-factor. This is an exhaustive finite-state proof for D<=2000, not a claim about every denominator. The conditional finite-state criterion applies to any D.

## 4. Application to infinite supports when e tends to infinity

Use the previously established all-forest compactness and uniform-tail estimate: an unbounded-a sequence of actual balances with e also tending to infinity has a subsequential infinite successor-closed support S, with unique parents and F(S)=2. Assume S differs from one infinite ascending chain by only finitely many vertices. Choose p_0 on this chain above all off-chain vertices and all attachment points of off-chain vertices to the chain. The initial finite set S0, containing every off-chain vertex and the chain through p_0, is downward closed. All later chain vertices have no ordinary children besides their immediate predecessor. Therefore their multipliers are 2^h5^t. The other roots of S0 are the top vertices of the finite disconnected components of S. Let D be their product (D=1 if none). Multiplicity-one cancellation gives

    F(S0)=2^W5^T/(D p_0),
    F(S0 union {p_1,...,p_i})=2^W5^T M_i/(D p_i),

with W>=1,T>=0. Taking limits using F(S)=2 yields q=2^(W-1)5^T/D, exactly the smooth-numerator rational limit from Section 3. Here gcd(D,10)=1. Consequently D<=2000 is impossible, including the case with no finite disconnected components. This does not assume that the 5-bearing count is bounded. If D>2000, the exact finite-state criterion is still applicable to that D but has not been universally proved. It is not a uniform bound on a for all original H2 solutions.

## 5. Multiple-ray gap obstruction

Suppose S has finitely many disjoint infinite ascending rays and only finitely many other vertices, with F(S)=R=u/v in lowest positive terms, R<=2. Cut each ray after a tip r_i, beyond all exceptional branching vertices, and include all other finite vertices in the downward-closed prefix S0. Its product has denominator dividing D, the product of its internal root primes (the tips and the roots of finite disconnected components). Because all remaining factors exceed 1, F(S0)<R, and exact rational arithmetic gives R-F(S0)>=1/(v D). If q_i are the respective next primes, the remaining reciprocal sum is at most sum_i 2/(q_i-1) by geometric growth. Also R-F(S0)<=R sum_(p outside S0)1/p<=4 sum_i 1/(q_i-1). Hence

    sum_i 1/(q_i-1) >= 1/(4 v D),
    min_i(q_i-1) <= 4 r v D, where r is the number of rays.

In particular simultaneous gaps with every next prime greater than 1+4 r v D cannot occur in a rational-product limit. This is a necessary growth restriction, not irrationality for arbitrary multiple rays; the product of irrational factors need not be irrational. The remaining case of general multiple rays is unresolved.

## 6. Verification, sources and limitations

Run `python -I -S` via the directory on sys.path (or ordinarily `python erdos1052_mixed_ray_audit.py`) to reproduce the independent trial division, finite-state checks and exact prefix exclusions; the latter imports `erdos1052_unbounded_five_prefix.py`. The recorded combined output ends `ERDOS1052_MIXED_RAY_AND_UNBOUNDED_FIVE_CERTIFICATES_ACCEPTED`. No floating-point optimization is used in these certificates.

- Original unchanged H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
- Previous single-ray note: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-single-ray-irrationality-20261130/diagnostics/ERDOS1052_SINGLE_RAY_IRRATIONALITY_20261130.md
- Graham, S. W., Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317–322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (finite prime-chain technique; not attribution of the new deductions).

The uniform upper bound on a over all H2 candidates is still missing. Theorem A gives a lower bound on off-chain vertices, not an upper bound on a in the surviving family. The finite-state result treats one-ray rational limits of specified denominators; it does not solve the multiple-ray case. No Lean kernel check was available in this environment.
