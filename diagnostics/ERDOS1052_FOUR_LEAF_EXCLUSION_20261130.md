# Erdős 1052 H2: all four-leaf supports excluded

2026-11-30. Research only. No Lean kernel acceptance or official H2 solution.

## Statement

Keep the exact H2 and its balance (E):
(2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p),
where P is the set of distinct odd primes except 5, e>=41, 8∤e, and the published H2 dyadic exclusions apply.

Use p->q when q is an ordinary odd prime other than 5 dividing p+1. Valuations of (E) force downward closure, ordinary multiplicity one, and at most one parent per vertex. Roots are precisely the ordinary primes in either source, with disjoint source supports. A leaf is a vertex with no ordinary child, i.e. p+1=2^h5^t. Write L for the leaf count.

**Theorem: L>=5 in every H2 candidate. If 3 is directly sourced or 4|a, then L>=10. If e=2 mod 4 and the unique bad prime b=2 mod 3 is 47 or 59, then L>=7.** These are all-exponent results, not a uniform upper bound on a.

Normalize F(P)=prod(1+1/p)=R(a,e)=2^(a+1)/(2^a+1)*5^e/(5^e+1)<2.

The verifier repeats the 39-case exact proof of a>=14: for a=1..13 and e odd, 2 mod 4, or 4 mod 8 the five-source forces 3,13,313 respectively. Close these together with the ordinary dyadic-source primes. Ordinary multiplicities cannot collide, the sum of v2(p+1) is a, and e=v5(2^a+1)+sum v5(p+1). The 39 cases consist of 12 source collisions, 19 successor collisions, 6 excess 2-budgets and 2 exact-budget cases giving e<41. a=0 is impossible by parity. Therefore R(a,e)>=R0=R(14,41).

## Exact all-prime leaf bound

Every vertex lies on the unique upward chain of at least one leaf. Along a chain, r-1>=2(p-1) when p|r+1. Hence the entire reciprocal tail above B is at most 2L/B, even with arbitrary branching, exponent or prime sizes. For B>2L,
F(P)<=F(P<=B)/(1-2L/B).

Recursively enumerate eligible ordinary descendant closures C(p) for p<=B, excluding collisions and declared sources as proper descendants. For every possible terminal leaf l, compute the maximal product f_l of a path from l to an eligible p<=B. The prefix product is at most the product of these f_l over its leaves: overlapping paths overcount factors >=1. Take the largest L weights, retaining leaves forced by mandatory vertices, and divide by 1-2L/B. All comparisons use exact fractions.

At most one b=2 mod 3 exists. With no b, 3 is parentless if present. At B=10^6 the exact no-b graph (sources={3}, without requiring 3 present) gives:

L:    3              4              5              6              7              8              9
U:    1.820231852643 1.914020635094 1.957721905860 1.974321871336 1.989807342846 1.996880636564 1.999667370635
bcut: 22             46             94             156            397            1334           18995

Every U<R0. When b exists remove C, b and all its ancestors. This removes no leaves (b has child 3; its ancestors each have a child in C). The complement G is downward closed, 3 is parentless in G, and it has the same leaves. Extremal geometric growth gives F(C)<=(b+1)/(b-1): for r_i>=2^i(b-1)+1 the product of (1+1/(2^i(b-1)+1)) telescopes. The bcut values above certify U*(b+1)/(b-1)<R0 for all b>=bcut.

If 3 is sourced, no b exists. If 4|a, t=v2(a)>=20 by H2 and 2^a+1=2 mod 3, 5∤2^a+1. Thus its unique bad source root b has ord_b(2) with v2=t+1, so b>=2^21+1 and C={b}. The exact comparison U_9*(1+1/(2^21+1))<R0 proves L>=10 in both cases.

## Reduce L<=4 to b=11

If L<=4, a,e even (an odd exponent directly supplies 3, inconsistent with b+1 supplying it), 4∤a, and b<46. The only options are 11,17,23,29,41. 17 is impossible because 9|18.

For e=2 mod4, source 13->7 excludes 41 (duplicate 7). Exact prefix search at B=100000 excludes b=23,29 with L<=4. The same search excludes b=47,59 with L<=6. For e=4 mod8, source 313->157->79 remains in G after removing C. The exact no-b four-leaf bound with sources={3,313}, mandatory={3,313} is 3355443200000000000/1803086959010197287, and multiplying by 30/28 gives <R0, eliminating b>=29. Exact prefix search excludes b=23 for this e-class.

The prefix search enumerates all disjoint unions of C(p) with prescribed sources as internal roots, forced vertices, <=L leaves, and product between R0*(1-2L/B) and 2 (strict upper end). Pruning a product already >=2 or whose maximal possible extension using one maximum factor per remaining leaf cannot reach the lower end is valid. External parents of the prefix roots are explicitly permitted. Exact empty searches have (L,b,source,visited): (4,23,13,1303), (4,29,13,539), (4,23,313,2789), (6,47,13,43388), (6,59,13,18857).

Thus the remaining case is b=11, a=2u, u odd>=7, e=2^s v, s=1 or2, v odd>=11. Since 5|u would force 41 from 2^10+1, 5∤u. Hence v5(2^a+1)=1 (2^r=-1 mod25 iff r=10 mod20).

## Four leaves force four disjoint chains

Set d=(u-1)/2 and z=2^d. Sophie Germain:
2^a+1=4z^4+1=(2z^2-2z+1)(2z^2+2z+1).
The two factors are odd, coprime (difference 4z), both >5, and exactly one has v5=1. Thus at least two ordinary roots are dyadic. The five-source 5^e+1 is divisible by 5^(2^s)+1=26 or626, with odd quotient >1, providing at least two ordinary roots there too by ordinary squarefreeness.

L=R+sum_over_nonleaves(child_count-1), with R root count. L<=4 implies R=L=4, exactly two roots on each source, and every component a single chain.

If u composite with prime divisor q>=7, q proper, the smaller 4^q+1 has at least two ordinary factors by the same identity, and its quotient in 4^u+1 is >1, 5-free and ordinary-coprime to it, a third ordinary root. If no such q, u is a power of 3 since 5 is excluded; 9|u and 4^9+1=5*13*37*109 supplies three ordinary roots. Thus u is prime. Likewise if v composite, choose proper prime divisor q and use the nested chain 5^(2^s)+1 | 5^(2^s q)+1 | 5^e+1; each strict odd quotient has a new ordinary prime. Hence v prime.

The Sophie Germain factor Rstar not divisible by5 must itself be prime (exactly two ordinary dyadic roots). The dyadic-source ordinary part is 1 mod3 since source=2 mod3 and 5 occurs once; there is at most one bad ordinary prime, so every ordinary dyadic root is 1 mod3. Mod 5 and 3, d=0,1,2,3 mod4 give respectively the undivided factor sign -, +, +, -, and residues 1,1,2,2 mod3. Thus only d=0 mod4 (minus) and d=1 mod4 (plus) survive.

Rstar+1=2(z^2 ± z+1), where the inner factor is odd, >1, and never divisible by5 (five residues suffice). The no-branching property and ordinary squarefreeness force q=z^2 ± z+1 prime.

## Eliminate the minus sign universally

d=0 mod4. Primality of 2^(2d)-2^d+1 implies d=2^t3^k with t>=2. Indeed write d=d0*m, d0=2^t3^k, gcd(m,6)=1. If m>1, X^2-X+1 with X=2^d0 is a proper divisor, since X^3=-1 modulo it, and X^m is X or 1-X for m=1 or5 mod6.

As 5|2^d-1, put w=2^d-1, Q_j=1+2^j w. Q_d=q is prime. For j>=2, Q_j+1=2 Q_(j-1), with Q_(j-1) odd, >1 and 1 mod5. Thus the entire chain Q_d,...,Q_1 is forced prime. Q_1=2^(d+1)-1 prime implies d+1 prime. If k=0, then d=2^t is nonzero mod3, so one of d+1, u=2d+1 is divisible by3, both >3 and both required prime.

If k>=1 set N=2^(2^t)+1 and j=2^(t+1)-1. Then 1<=j<=d, N|2^d+1 and 2^(j+1)=1 mod N. Therefore Q_j=1+2^j(2^d-1)=0 mod N, but Q_j>N>1. Contradiction.

## Eliminate the plus sign universally

d=1 mod4. Primality of 2^(2d)+2^d+1 forces d=3^k by the analogous proper divisor X^2+X+1 when d=3^k*m, m>1 coprime to3 (X^3=1 modulo the divisor). Since d=1 mod4 and d>=3, k is positive even, d>=9. Put x=z(z+1). The prime q0=x+1 has q0+1=x+2 with v2=1 and v5=0 (z=2 mod5). Thus q1=x/2+1 is prime. Then q1+1=(x+4)/2 has v2=1, and v5=1 because d=9^j is 1 or9 mod20, giving z=2 or12 mod25 and x+4=10 mod25. Thus q2=(x+4)/20 must be prime. But x=0 mod3, so q2=2 mod3 and q2>=13133>11. This contradicts the unique bad prime b=11.

Both cases are impossible. L>=5. QED.

## Further restriction

Bang-Zsigmondy applied to primitive divisors of 2^(2^(t+1)d)-1 for d|oddpart(a) and 5^(2^(s+1)d)-1 for d|oddpart(e) yields distinct ordinary source roots of those exact orders, except potentially 5 at t=1,d=1. The base-2 exponent-6 exception cannot occur in a genuine balance (a odd multiple of3 implies 9|2^a+1). Consequently L >= tau(oddpart(a))+tau(oddpart(e))-1_{v2(a)=1}. With bounded L and bounded v2(a), an unbounded-a family must have unbounded odd prime factors in a. This does not bound L or a in general.

## Reproduction

Run python -I -S diagnostics/erdos1052_leaf_bound_verify.py. Expected end marker: ERDOS1052_FOUR_LEAF_EXCLUSION_CERTIFICATE_ACCEPTED. All numerical inequalities are checked exactly, while Sections 4-6 are universal mathematical arguments. No Lean or upstream acceptance is claimed. Multiple-ray irrationality and the full uniform a bound remain open.

Original: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
Prior smooth-ray theorem: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-general-smooth-ray-20261130/diagnostics/ERDOS1052_GENERAL_SMOOTH_RAY_20261130.md
Graham: https://www.fq.math.ca/Scanned/27-5/graham.pdf
Bang-Zsigmondy statement: https://mathworld.wolfram.com/ZsigmondyTheorem.html
