# Erdős 1052 H2: mixed-base rays and low off-ray-count exclusion
2026-11-30. Research only; H2 remains open. No Lean kernel acceptance.

Assume (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p), where P is a finite set of distinct odd primes excluding 5. Every ordinary odd prime has multiplicity one across the left-side factors. Thus the graph p->q for ordinary q|p+1 is downward closed, strictly descending, with unique parents. Source primes have no supported parent. Let F(P)=prod(1+1/p)=R(a,e)=2^(a+1)/(2^a+1)*5^e/(5^e+1), L(P)=maximum chain vertex count, K(P)=|P|-L(P).

## Unbounded-five exclusion
If e>=41 and 8 does not divide e, then a>=14 and K(P)>=6. For e odd or e=4 mod 8, K(P)>=8. No bound on the number of five-bearing vertices, prime sizes, or chain length is assumed.

The e-classes force the parentless source 3,13,313 respectively, since 5^1,5^2,5^4 are -1 modulo the corresponding prime. For a=0 the left has at least two factors 2 but the right only one. For a=1..13, close all ordinary prime factors of 2^a+1 and the given five-source under successors. The 39-case exact audit gives 12 source collisions, 19 successor collisions, 6 cases exceeding the total budget sum v2(p+1)=a, and 2 cases filling it exactly but forcing e=v5(2^a+1)+sum v5(p+1)<41. Hence a>=14.

For K(P)<=K and cutoff B>K+2, sum_{p>B}1/p <= (K+2)/B=g: at most K off-chain primes contribute K/B, and a chain has p_next-1>=2(p-1), giving the remaining 2/B. Its prefix S satisfies K(S)<=K and (1-g)R(a0,41)<=F(S)<2 when a>=a0. Enumerate each eligible descendant closure C(p) and depth d(p) by exact recursive factorization. Every closed prefix with unique parents is a disjoint union of closures of its internal roots. Choose the maximum-depth root (tie: largest prime); the other closures have total size <=K-|C(p)|+d(p). Require source roots as specified, and prune a branch only if its product reaches 2 or if its product times the factors of the smallest available additional primes allowed by the size budget is below the necessary lower bound. All comparisons exact Fraction arithmetic. Every actual prefix is enumerated or safely pruned, including prefixes with parents above B.

Executed empty searches (K,B,a0,mandatory source,examined):
(3,256,7,none,33); (4,8192,9,none,1575);
(7,4096,14,3,71); (5,65536,14,13,34513);
(7,16384,14,313,43490).
The last three prove the claimed necessary K bounds for all H2 candidates. The first two give unconditional a<=6 for K<=3 and a<=8 for K<=4 when e>=41 even without restricting e modulo 8.

## Mixed-base rational remainder graph
Let increasing ordinary primes p_i satisfy p_i+1=m_i*p_(i-1), m_i=2^h_i*5^t_i, h_i>=1,t_i>=0. Assume eventually p_i=1 mod 3 (holds for all but finitely many primes in any collision-free support). Set M_i=prod_{j=1}^i m_j. If q=lim p_i/M_i=C/D where C=2^u5^v and gcd(D,10)=1, define z_i=D*p_i-C*M_i. Telescoping gives z_i=D*sum_{j>i} M_i/M_j, so 1<=z_i<=D, z_i odd and gcd(z_i,D)=1 for i>=1. Eventually z_i != D mod 3 and h_i+t_i odd. If infinitely many t_i>0, eventually 5 does not divide z_i because 5 divides M_i and p_i!=5. The state recurrence is z_next=m_next*z-D.

Enumerate states z with these properties, and all edges z->w=m*z-D with allowed m<=2D. If every strongly connected component has at most one outgoing edge per vertex inside the component, every infinite path is eventually periodic. Its multipliers are then periodic. One period gives an affine map x->Mx-c with M a 2,5-smooth number; modulo the prime at the beginning of a period this is a permutation, so its orbit from 0 returns to 0. A strictly larger prime is divisible by the starting prime, contradiction. If only finitely many t_i>0, the recurrence with powers of 2 alone is deterministic (at most one power of two in D<mz<=2D), so periodicity gives the same contradiction.

Exact certificate for D<=2000 coprime to 10: all 800 denominators, 202701 vertices, 121114 edges, 56 cyclic SCCs, none has internal branching. General criterion holds for arbitrary D but not verified universally.

Application: in an unbounded-a,e sequence, the previous all-forest compactness gives a limit support S with F(S)=2. If all but finitely many vertices belong to one infinite ray, choose a starting p0 beyond all attachments. Finite downward-closed prefix consisting of the other vertices and p0 has F=2^W5^T/(D*p0), where D is the product of roots of finite disconnected components. Later pure mixed-base ray extension telescopes; F(S)=2 implies q=2^(W-1)5^T/D. Hence D<=2000 is impossible, without bounding five-bearing vertices. This includes no finite components. The case of arbitrary large D or multiple rays remains open.

## Multiple ray necessary gap
For a rational limit R=u/v<=2 with finitely many disjoint infinite rays and finitely many off-ray vertices, truncate beyond attachments at tips r_i. Let D be product of root primes of the downward-closed prefix, including the tips, and q_i the next primes. Its product is strictly below R and has denominator dividing D. Thus 1/(vD)<=R-F(prefix)<=R sum_tail 1/p<=4 sum_i 1/(q_i-1). In particular min_i(q_i-1)<=4*r*v*D where r is number of rays. This constrains simultaneous large gaps but does not prove general irrationality of products of multiple rays.

Reproduction: see erdos1052_unbounded_five_prefix.py and erdos1052_mixed_ray_audit.py. Actual run: ERDOS1052_MIXED_RAY_AND_UNBOUNDED_FIVE_CERTIFICATES_ACCEPTED. Original target: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
The new lower bound on K does not imply the original uniform upper bound on a. No upstream submission or Lean verification.
