# Erdős 1052 H2 — global exclusion of 41 and forced small-prime cores

**2026-11-30. Research-only. The original H2 uniform upper bound remains open.**
This work strengthens the previous `erdos1052_e2mod4_proof.md` by excluding an entire source branch for all allowed exponents, and obtaining additional necessary conditions on the five surviving exceptional-prime branches. All finite certificate comparisons are exact. No Lean kernel check has been run on these new results.

## 1. Setting

Let a,e be positive integers and P a finite set of distinct odd primes other than 5. The unchanged balance is

```
(2^a+1)(5^e+1) * product_{p in P}(p+1)
  = 2^(a+1) 5^e * product_{p in P}p.                   (E)
```

Consequently F(P)=product_{p in P}(1+1/p)=R(a,e), where

```
R(a,e) = (2^(a+1)/(2^a+1))*(5^e/(5^e+1)).
```

R increases with both a and e. Every ordinary odd prime q other than 5 has total multiplicity exactly one across the two sources and the successors if q belongs to P, and multiplicity zero otherwise. Draw an edge p -> q when q|p+1 with q odd and q !=5. Each successor belongs to P, appears with exponent one, and has at most one parent. Each edge strictly decreases prime size, since p+1 >= 2q. A prime dividing either source has no parent. Distinct primes congruent to 2 modulo 3 cannot coexist in P because each supplies 3.

## 2. Theorem A (global, no hypothesis that 41 is a source)

**For every exact balance (E) with a>=6 and e>=3, 41 is not in P.**
In particular, whenever e>=3, a cannot be an odd multiple of 10. Thus the previously Lean-verified source bound v5(2^a+1)<=2 improves mathematically to v5(2^a+1)<=1 in the present repeated-five setting with e>=3.

### Proof

Assume 41 belongs to P. Its successor factor 42=2*3*7 forces 3,7 into P; their only supported parent is 41. Every other prime in P except 3 is 1 modulo 3. In particular 13 cannot occur because 13+1 supplies 7 again.

Use B=1000. Enumerate recursively in increasing order every odd prime p<=B other than 5 with p=3, p=41, or p=1 (mod 3). Its ordinary successors are all below p. Retain p only if each successor occurs with exponent one and has an already admissible descendant closure; these closures and {p} must be pairwise disjoint. Write C(p) for the resulting closure, including p. Finally, remove p whenever 7 belongs to C(p), p is not 7, and 41 is not in C(p). Indeed, any path to 7 in the actual support must pass through 41, its unique parent. This is a necessary condition, not a sufficient description of actual balanced supports. The exhaustive sieve and recursive exact factorization give 27 retained primes. The undirected components of their ordinary successor graph, and exact maxima over subsets of each component that are closed under successors, have unique parents, and include 3,7,41 wherever applicable, are as follows.

| Candidate component | Maximizing subset | Product upper bound | Maximum small roots |
|---|---|---:|---:|
| 3,7,41,163,409 | 3,7,41,163 | 256/163 | 1 |
| 19,37,73,151,379,607,739,757 | 19,37,73 | 80/73 | 1 |
| 31,61,487,619,991 | 31,61,487 | 512/487 | 1 |
| 79,157,313,631 | 79,157,313 | 320/313 | 1 |
| 127 | 127 | 128/127 | 1 |
| 199,397 | 199,397 | 400/397 | 1 |
| 499,997 | 499,997 | 1000/997 | 1 |

The exact verifier exhausts 31 feasible component subsets in total. There are no edges between these components. Every actual finite prefix is among the feasible subsets, so its product is at most 171798691840000000/91174449403139467, and the number of roots (vertices with no parent within the prefix) is at most 7. No assumption is made about a root having a parent outside the prefix, or being a source.

**Uniform infinite tail.** For any p>B in P, repeatedly follow an ordinary successor, choosing one when there are several. Since prime size decreases, the path reaches a first small prime q<=B, or a terminal leaf ell>B. If it reaches q, q has no small parent because its parent on the path exceeds B and is unique. The upward chain from its first large parent r>B has reciprocal sum at most 2/(r-1)<=2/B, because each edge from parent p to child q satisfies p-1>=2(q-1). If it ends at a terminal leaf ell>B, then ell+1=2^h*5^t with h>=1 and t>=0. As ell is 1 mod 3 (41<B), h+t is odd. The reciprocal sum of ell and all its ancestors is at most 2/(ell-1)<=4/(ell+1). Summing over all such smooth numbers, even composite candidates, gives a valid upper bound. Every large vertex is accounted for, and overcounting is harmless. Thus

```
T(B) = 4 * sum_{h>=1,t>=0,h+t odd,2^h*5^t>B} 1/(2^h*5^t).
```

This is an explicitly summable convergent series: for each t with 2*5^t<=B, choose the first h satisfying the inequality and parity, then sum in h with ratio 1/4. For remaining t, sum h first (2/3 for even t; 1/3 for odd t), then sum t in pairs with ratio 1/25. At B=1000, T=2303/144000. Therefore the reciprocal sum of all large primes is at most beta=7*2/1000+T=4319/144000<1. The elementary inequality product_i(1+x_i)<=1/(1-sum_i x_i), for x_i>=0 and sum_i x_i<1, yields

```
F(P) <= (171798691840000000/91174449403139467)/(1-beta)
     = 24739011624960000000000/12735338267079923890027
     < 1600/819 = R(6,3) <= R(a,e).
```

This contradicts (E). All displayed fractions and the finite subset bounds are checked with integer arithmetic. This proves Theorem A for arbitrarily large a,e and prime factors.

If a=10u with u positive odd, then 41|2^10+1=1025|2^a+1. Hence 41 belongs to P and a>=10, contradicting Theorem A for e>=3. Moreover 2^20=1 mod 25 and the unique exponent r in [0,19] with 2^r=-1 mod 25 is r=10, so 25|2^a+1 would imply precisely a=10 mod 20. Thus 25 does not divide 2^a+1. No use of the original H2 residue exclusions is needed for this corollary.

## 3. Theorem B (small forced cores for e=2 mod 4)

Use the preceding e=2 mod 4 research certificate and the original H2 assumptions: e>=41, a=2 mod 4, 5 does not divide a/2, 13 is sourced by 5^e+1, 7 has unique parent 13, and the unique prime b=2 mod 3 in P belongs to {11,23,29,47,59}. Since a>=10 and a=10 is excluded, a>=14.

The following are further necessary conditions, with no upper bound on a,e or the prime factors:

| b | Extra forced primes or disjunction |
|---:|---|
| 11 | 19 belongs to P, OR all of 31,61,79 belong to P |
| 23 | 19,31 |
| 29 | 19,31,37 |
| 47 | 19,31,37,61,79 |
| 59 | 19,31,37,61,73,79,127,157 |

For b=11, the three excluded absence sets are {19,31}, {19,61}, {19,79}. For the other four cases, exclude absence of each listed prime separately. All have exact upper log bounds less than L14=the rational lower bound for log R(14,41) defined below. In particular, b=59 and 157 absent implies upper log <0.692697 whereas L14>0.69308.

## 4. Theorem C (strong forced core when 3 has no internal parent)

Suppose e>=41, a>=14. If 3 is a source (either a or e is odd, and a genuine balance forbids both being odd), then all primes other than 3 in P are 1 modulo 3. The following 15 primes must belong to P in addition to 3:

```
7,13,19,31,37,61,73,79,103,127,157,199,313,397,499.
```

The same forced list holds in the original H2 branch with 4|a. In that case the original dyadic exclusions imply v2(a)>=20. As 2^a+1 is 2 mod 3 and not divisible by 5, a unique prime b=2 mod 3 divides this source. It supplies 3 and has no supported parent; ord_b(2) has 2-adic valuation v2(a)+1, so b>=2^21+1. Remove only b from P to obtain G. Then G is closed under successors, 3 is present and parentless in G, and all other members are 1 mod 3. The log contribution of b is at most 1/(2^21+1), already included in every no-exception certificate comparison. Hence the same list holds in G and in P. (This argument does not cover the even-even branch with an internal exceptional parent.)

In both cases, 103+1=8*13 locks the unique parent of 13 to 103. Therefore 13 cannot divide either source. Since 2 has order 12 modulo 13 and 5 has order 4, this gives a!=6 mod12 and e!=2 mod4. In the odd-e branch where the previously verified auxiliary result gives a=2 mod4, it follows that 3 does not divide a (for a>=14). Further parent locks include 13->7, 37->19, 73->37, 61->31, 157->79, 313->157, and 397->199. These are exact uniqueness constraints rather than a bound on a.

## 5. Exact proof of Theorems B and C

Use the same unbounded-tail argument as in Section 2. For each case take B=100000 (1000000 for b=59), and enumerate admissible recursive closures as before, but now forbid every descendant of a declared parentless vertex to have that vertex as a proper descendant, and delete every closure containing a forbidden prime. For B use source={13}, force {3,7,13,b}; for C use source={3}, force {3}, forbid each tested prime in turn. All other ordinary successors remain in the eligible set. If x_p indicates presence of an eligible prime in the prefix, then for all q,

```
 sum_{p:q is an ordinary successor of p} x_p <= x_q.
```

The number of roots eligible for a large parent is exactly R0=sum_{p not declared parentless} x_p - sum_p |ch(p)| x_p, where ch(p) is the set of ordinary successors. Then the unbounded tail gives

```
log F <= sum_{p<=B} x_p log(1+1/p) + (2/B)*R0 + T(B).
```

Let D=10^10. The exact alternating-series upper bound using 13 terms is u(p)=sum_{i=1}^{13} (-1)^(i+1)/(i*p^i). Put w_p=ceil(D*u(p))+(2D/B)(1_{p not declared parentless}-|ch(p)|). For any proposed nonnegative integer multipliers y_q, multiply the nonnegative constraint x_q-sum_{p:q in ch(p)}x_p by y_q and add:

```
sum_p w_p*x_p <= sum_p (w_p+y_p-sum_{q in ch(p)} y_q)*x_p.
```

Bound each forced x_p by its exact value 1, and each free term by the positive part of its coefficient. Divide by D and add exact T(B). This is valid for every feasible binary assignment, not just the numerical optimizer. In C add 1/(2^21+1) to handle the high-v2(a) branch. Lower bound log R(14,41) by 2*sum_{i=0}^{11} ((R-1)/(R+1))^(2*i+1)/(2*i+1). The exact verifier checks each of the 36 rational inequalities strictly; even the smallest margin in C exceeds 0.0000514. Thus every corresponding missing-prime case contradicts (E). No unbounded prime range has been truncated.

## 6. Reproduction and remaining target

- `erdos1052_global_followup_verify.py` is a standard-library-only exact verifier; run with `python -I -S erdos1052_global_followup_verify.py` and the accompanying JSON certificate in the same directory.
- `erdos1052_global_followup_generate.py` proposes multipliers using SciPy; this is not trusted for verification. No SciPy or LP solver is needed to check the result.
- The original upstream H2 is https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean . The previous source-valuation result is https://github.com/miracleyacchi-lab/open-math-agents/pull/50 .

The exact checks establish a global arithmetic exclusion and further support restrictions. The five exceptional-prime cases in e=2 mod4 still survive; no uniform upper bound on a in those cases or in the remaining parity branches has been established. The forced cores need a new global argument controlling all remaining components or excluding all possible infinite-support limits. These statements are not the official H2 solution, and neither a Lean-kernel acceptance nor an upstream PR acceptance is claimed.
