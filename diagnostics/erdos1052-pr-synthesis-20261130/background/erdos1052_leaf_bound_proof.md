# Erdős 1052 H2: exclusion of every support with at most four terminal primes

2026-11-30. Research-only. The official H2 remains open. The mathematical argument and exact Python certificates below do not constitute Lean kernel acceptance.

## 1. Setting and theorem

Use the unchanged balance for the assigned H2,

```
(2^a+1)(5^e+1) product_{p in P}(p+1) = 2^(a+1) 5^e product_{p in P} p.  (E)
```

Here P is a finite set of distinct odd primes other than 5, a>=1, e>=41, 8 does not divide e, with the other official H2 hypotheses retained. In particular, for 4|a the published dyadic exclusions imply v2(a)>=20. Put F(P)=product(1+1/p) and R(a,e)=2^(a+1)/(2^a+1)*5^e/(5^e+1), so F(P)=R(a,e)<2. Write p->q for an ordinary prime q other than 2,5 dividing p+1. Valuations of (E) imply downward closure, multiplicity one, and at most one parent per vertex; edges strictly decrease prime size. The roots are precisely the ordinary primes dividing the two sources. The sources have disjoint ordinary prime supports. A terminal leaf has no ordinary child, equivalently p+1=2^h 5^t. Let L be the number of terminal leaves.

**Theorem. Every original H2 candidate has L>=5.** If 3 is supplied directly by a source, or 4|a, then L>=10. In the e=2 mod 4 case, b=47 or 59 additionally implies L>=7, where b denotes the unique ordinary prime 2 mod 3 when one exists. No upper bound on a,e, prime sizes, or path lengths is used. The proof gives no absolute upper bound on a.

The original H2 has a>=14: the exact verifier repeats the 39-case small-a proof. For each a=1,...,13 and e-class, the forced five-source prime is 3,13,313 respectively (5^1,5^2,5^4 are -1 modulo them, and odd multiples preserve the divisibility). Close the union of this prime and all ordinary prime factors of 2^a+1 under successors. A duplicate ordinary factor anywhere is forbidden. Otherwise the exact 2-adic ledger is sum v2(p+1)=a, since v2(5^e+1)=1. The forced support either exceeds the ledger or fills it and the 5-adic ledger then forces e<41. Counts: 12 source collisions, 19 successor collisions, 6 exceeded 2-budgets, 2 exact-budget contradictions. a=0 is impossible because both sources would be even but the RHS has only one factor 2. Thus R(a,e)>=R(14,41)=:R0.

## 2. Unbounded-prime upper bounds using a leaf budget

Every vertex lies on the upward chain from at least one terminal leaf; each upward chain is unique because parents are unique. Along it, if p|r+1 for consecutive odd primes, r-1>=2(p-1). Thus all vertices of a single such chain above B have reciprocal sum <=2/B (the first r>B has r-1>=B, and subsequent r-1 grow at least geometrically). Summing over at most L leaves proves the full infinite-tail bound

```
sum_{p>B} 1/p <= 2L/B,
F(P) <= F(P<=B)/(1-2L/B)  (B>2L).
```

The product inequality follows by induction from product(1+x_i)<=1/(1-sum x_i) for nonnegative x_i of total <1. No large prime is omitted from this bound.

To bound the prefix, enumerate all eligible ordinary primes p<=B in increasing order. Require all ordinary children of p to have multiplicity one, already admitted descendant closures, and pairwise disjoint closures; reject any closure containing a declared source as a proper descendant. This constructs every possible individual descendant closure C(p), possibly allowing additional impossible candidates. A closed collision-free prefix is a union of pairwise disjoint C(p) rooted at its internal roots (external parents are allowed). For every eligible terminal l compute f_l, the maximum product along a path from l to any eligible p<=B containing it. Since every prefix vertex is covered by a leaf-to-root path, its product is at most the product of f_l for its leaves, even when paths overlap. To upper-bound all prefixes with <=L leaves choose the L largest f_l, retaining the leaves forced by any mandatory vertices. Divide by 1-2L/B for the entire large-prime tail. The verifier computes these bounds exactly with Fraction, without LP or floats for decisions.

At most one ordinary b=2 mod 3 can be supported, since two would supply 3 twice. If no b exists, 3 has no ordinary parent, whether or not 3 is present. The allowed graph with b=None and sources={3} covers this case without assuming that 3 is present. At B=10^6 the exact bounds U_L (rounded here for readability) are:

| L | U_L | sufficient integer lower bound on b for exclusion after removing its ancestor chain |
|---:|---:|---:|
| 3 | 1.8202318526426 | 22 |
| 4 | 1.9140206350943 | 46 |
| 5 | 1.9577219058602 | 94 |
| 6 | 1.9743218713361 | 156 |
| 7 | 1.9898073428463 | 397 |
| 8 | 1.9968806365639 | 1334 |
| 9 | 1.9996673706346 | 18995 |

All U_L<R0 (~1.9998779371376). If 3 is directly sourced then b cannot exist. Thus L>=10 in the sourced-3 case.

When b exists, 3 belongs to P and has parent b. Remove C, the upward chain of b and all its ancestors. This removes no leaves, since b has child 3 and each ancestor has its preceding chain vertex as child. The complement G is downward-closed: if it had a child in C it too would be an ancestor of b. Hence it has the same leaves, 3 parentless, and no ordinary bad prime. For r_i the successive ancestors of b, r_i>=2^i(b-1)+1. The product on this extremal geometric chain telescopes, giving F(C)<=(b+1)/(b-1). Therefore F(P)<=U_L*(b+1)/(b-1). The table's last column is computed by exact rational arithmetic and certifies the strict inequality U_L*(b+1)/(b-1)<R0 for all b at least that value.

If 4|a, let t=v2(a)>=20 by H2. Since 2^a+1=2 mod 3 and is not divisible by 5, its ordinary factors include a b=2 mod 3. That unique b is a source root and its order of 2 modulo b has 2-adic valuation t+1 (the order divides 2a but not a). Hence b>=2^(t+1)+1>=2^21+1. Here C={b}. The exact certificate U_9*(1+1/(2^21+1))<R0 shows L>=10.

## 3. Reduce L<=4 to the exceptional prime 11

Assume L<=4. From section 2 a b exists, 4 does not divide a, and b<46. As b is an ordinary odd prime 2 mod 3, b is one of 11,17,23,29,41. The prime 17 is impossible because 9|18 and the RHS has 3 at most once. Both a,e must be even: either odd exponent supplies 3 directly from a source, inconsistent with b+1 also supplying 3.

For e=2 mod 4 the prime 13 divides the five-source and 13->7. This immediately excludes b=41 since 41+1 also supplies 7. For b=23 and 29, the exact prefix search at B=100000 excludes all <=4-leaf prefixes with required 13 source and {3,7,13,b} present. It uses only F(prefix)>=R0*(1-2L/B) and F(prefix)<2, downward closure, unique parents and the leaf budget. All feasible prefixes are unions of disjoint closures. Starting with the required source closures, visit other closures in descending product order. Each costs at least one leaf; safely prune only if adding even the current maximal factor once per remaining leaf cannot reach the necessary lower product, or the product is already >=2. This is exhaustive for all actual prefixes; a source root inside the prefix is always an internal root. No numerical optimization is involved. In the same way the verifier excludes L<=6 for b=47,59 in this e-class, independently of the present L<=4 argument.

For e=4 mod 8 the source prime 313 forces the fixed chain 313->157->79. It is not removed by C: 313 is a source and none of its descendants is b. Use the no-b graph with sources {3,313} and mandatory {3,313} for G. Its exact four-leaf upper is 3355443200000000000/1803086959010197287; multiplying by 30/28 (all b>=29) is strictly less than R0. This excludes b=29,41. For b=23 the same exact prefix search with source 313 and mandatory {3,23,313} excludes all L<=4.

The only remaining case is b=11, a=2u with u odd>=7, e=2^s v with s=1 or 2 and v odd>=11. If 5|u then a=10 times an odd integer, so 41 divides 2^a+1 and would be a second bad prime. Hence 5 does not divide u and v5(2^a+1)=1 (the unique r modulo 20 with 2^r=-1 modulo 25 is 10).

## 4. Four leaves force four disjoint chains and prime odd exponents

For u odd>=7 put d=(u-1)/2 and z=2^d. The Sophie Germain identity gives

```
2^a+1=4z^4+1=(2z^2-2z+1)(2z^2+2z+1).
```

These two odd factors are coprime (their difference is the power of 2, 4z), both exceed 5, and exactly one contains 5 to exponent one. Thus there are at least two ordinary dyadic-source roots. The five-source also contains at least two ordinary roots: 5^(2^s)+1 (26 or 626) divides 5^e+1, its quotient is odd, >1 and coprime to all ordinary factors of the smaller source by multiplicity one.

A finite forest with R roots and L leaves satisfies L=R+sum_{p with children}(#children(p)-1). Hence L<=4 forces R=L=4, exactly two ordinary roots from each source, and no vertex with two or more ordinary children. Each component is a single chain.

If u composite has a prime divisor q>=7, the smaller source 4^q+1 has at least two ordinary factors by the same Sophie Germain argument (5 does not divide q), and divides 4^u+1 with a quotient >1 having no factor 5. By ordinary squarefreeness the quotient supplies a third ordinary prime, impossible. If there is no such q, then u is a power of 3 (5 excluded); since u>=7, 9|u, and 4^9+1=5*13*37*109 supplies three ordinary primes. Thus u is prime. Similarly if v composite, a proper prime divisor q of v gives two successive strict odd quotients in 5^(2^s)+1 | 5^(2^s q)+1 | 5^e+1. Each quotient has an ordinary prime disjoint from the previous ones, giving at least three five-source roots. Hence v is prime as well.

Exactly one of the two Sophie Germain factors is not divisible by 5. Call it Rstar. Because there are exactly two ordinary dyadic roots and the factors are coprime, Rstar itself must be prime. All ordinary dyadic-source roots are 1 mod 3: the source is 2 mod 3, contains 5 exactly once, and has at most one ordinary 2-mod-3 factor, so the sign of its ordinary part must be +1.

Reducing the factors modulo 5 and 3 gives the following exhaustive table, verified by residues (d mod 4):

| d mod 4 | factor not divisible by 5 | its residue modulo 3 |
|---:|---|---:|
| 0 | 2z^2-2z+1 | 1 |
| 1 | 2z^2+2z+1 | 1 |
| 2 | 2z^2+2z+1 | 2 |
| 3 | 2z^2-2z+1 | 2 |

Only the first two rows survive. Since Rstar+1=2(z^2 ± z+1), with the inner factor odd, >1 and not divisible by 5 (check residues z mod 5), and every vertex has at most one ordinary child, the integer q=z^2 ± z+1 is itself a prime in P. Multiplicity one prevents a prime power with exponent >1 from evading this conclusion.

## 5. Eliminate the minus sign for all d

Here d=0 mod 4. The primality of q=2^(2d)-2^d+1 implies d=2^t3^k with t>=2, k>=0. Indeed, if d=d0 m with d0=2^t3^k and m>1 coprime to 6, the smaller integer X^2-X+1 (X=2^d0) divides (X^m)^2-X^m+1. This follows from X^3=-1 modulo X^2-X+1, so X^m is either X or 1-X modulo it when m=1 or 5 mod 6. The smaller divisor is >1 and proper, contradicting primality.

Since 5|2^d-1, put w=2^d-1. For j=d,d-1,...,1 define Q_j=1+2^j w. Q_d=q is prime. For j>=2, Q_j+1=2Q_(j-1), and Q_(j-1) is odd, >1, and 1 mod 5. Because every component is a chain, ordinary squarefreeness forces Q_(j-1) to be prime too. All these primes are therefore forced without bounding d.

In particular Q_1=2^(d+1)-1 is prime, so d+1 must be prime. If k=0, then d=2^t is nonzero mod 3, so one of d+1 and u=2d+1 is divisible by 3. Both are >3 and both required prime. Contradiction.

If k>=1, set N=2^(2^t)+1 and j=2^(t+1)-1. We have 1<=j<=d since d>=3*2^t, and N divides 2^d+1 because d/2^t is odd. Thus 2^d=-1 mod N and 2^(j+1)=1 mod N. Consequently

```
Q_j = 1+2^j(2^d-1) = 0 mod N.
```

But 1<N<Q_j (d>=3*2^t). This contradicts the forced primality of Q_j. The minus sign is impossible for every d.

## 6. Eliminate the plus sign for all d

Here d=1 mod 4. Primality of q=2^(2d)+2^d+1 forces d=3^k: if d=3^k m with m>1 coprime to 3, then X^2+X+1 divides X^(2m)+X^m+1 for X=2^(3^k), using X^3=1 and m=1 or 2 mod 3. Again the divisor is nontrivial and proper. Since d=1 mod 4, k is even; d>=3 implies k>=2, d>=9.

Put x=z(z+1) and q0=x+1. Since d=1 mod 4, z=2 mod 5, so q0+1=x+2 has v2=1 and v5=0. The path property forces q1=x/2+1 prime. Now q1+1=(x+4)/2 has v2=1 (d>=9). Since d=3^(2j)=9^j, its residue modulo 20 is 1 or 9, giving z=2 or 12 mod 25; either way x+4=10 mod 25. Thus v5(q1+1)=1. The path property forces

```
q2=(x+4)/20
```

prime in P. But z=-1 mod 3, so x=0 mod 3, and q2=2 mod 3. Also q2>=13133>11, already at d=9. This contradicts the unique bad prime b=11. The plus sign is impossible for every d.

The two cases exhaust L<=4. Therefore L>=5. QED.

## 7. Additional arithmetic consequence for bounded leaf count

Independently of the four-leaf classification, write a=2^t u, e=2^s v with u,v odd. The Bang-Zsigmondy theorem on primitive prime divisors of x^m-1 gives an ordinary root of exact order 2^(t+1)d for each d|u, except possibly the root 5 at t=1,d=1. The exceptional (x,m)=(2,6) cannot occur in a genuine balance: it would require a odd and 3|a, which makes 9 divide 2^a+1. For x=5, each d|v gives a distinct ordinary root of exact order 2^(s+1)d, with no exceptions. Roots from the two sources cannot coincide. Thus, with tau denoting divisor count,

```
L >= number_of_roots >= tau(u)+tau(v)-1_{t=1}.
```

In a family with bounded L and bounded t, if a is unbounded, its odd part cannot have all prime factors in any one fixed finite set: each exponent in the odd part is bounded by its divisor count, and that would bound u. This is a necessary structural restriction, not the unconditional bound sought by H2. Source: Bang-Zsigmondy theorem as stated in https://mathworld.wolfram.com/ZsigmondyTheorem.html . This theorem is not needed for the four-leaf exclusion above, which uses the elementary identities instead.

## 8. Scope and reproducibility

Run `python -I -S erdos1052_leaf_bound_verify.py` in the same directory. Its exact prefix cases exclude (L,b,source)=(4,23,13),(4,29,13),(4,23,313),(6,47,13),(6,59,13); it verifies the large-prime bounds and modular identities and repeats the 39 small-a exclusions. Sections 4–6 are universal algebraic deductions, not extrapolation from the finite modular regressions. The verifier output is `ERDOS1052_FOUR_LEAF_EXCLUSION_CERTIFICATE_ACCEPTED`.

The restriction L>=5 is **not** an upper bound on a and does not solve the original H2. The general irrationality of products of multiple independent infinite smooth prime rays remains unproved. No Lean proof or upstream submission is claimed.

- Unchanged H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
- Earlier general smooth-ray proof: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-general-smooth-ray-20261130/diagnostics/ERDOS1052_GENERAL_SMOOTH_RAY_20261130.md
- Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, for the finite prime-chain approach: https://www.fq.math.ca/Scanned/27-5/graham.pdf
