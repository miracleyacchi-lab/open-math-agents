# Erdős 1052 H2: global exclusion of 41

Research-only, 2026-11-30. This proves an all-exponent necessary condition, not the original H2. No Lean kernel audit is claimed.

Let a,e be positive integers and P a finite set of distinct odd primes excluding 5, satisfying the unchanged balance

    (2^a+1)(5^e+1) prod(p+1) = 2^(a+1) 5^e prod(p).

**Theorem:** If a>=6 and e>=3, then 41 is absent from P. In particular, for any a>=1 and e>=3, 25 does not divide 2^a+1.

Proof. Every ordinary odd prime appears in the factors on the left exactly once if it is in P and otherwise zero times. Thus edges p -> q (q an odd prime other than 5 dividing p+1) descend in prime size, are closed in P, and have at most one parent per vertex. If 41 belongs to P, its factor 42 forces 3 and 7, with 41 their unique parent. No other prime 2 mod 3 can belong to P. Recursively enumerate admissible primes up to B=1000, retaining only p=3,41 or p=1 mod 3, whose ordinary children have multiplicity one and admissible pairwise disjoint closures. If the closure contains 7 and p!=7, it must contain 41, by the unique-parent property. This gives the following 27 primes in seven independent connected components. Exhaust every subset in each component for successor closure and unique parents, including the forced vertices 3,7,41. The maximum normalized product and maximum number of internal roots are:

| Component | Max product | Max roots |
|---|---:|---:|
| 3,7,41,163,409 | 256/163 | 1 |
| 19,37,73,151,379,607,739,757 | 80/73 | 1 |
| 31,61,487,619,991 | 512/487 | 1 |
| 79,157,313,631 | 320/313 | 1 |
| 127 | 128/127 | 1 |
| 199,397 | 400/397 | 1 |
| 499,997 | 1000/997 | 1 |

The accompanying independent stdlib verifier checks all these claims, including 31 feasible component subsets. No assumption is made that small roots are source primes: they can have parents outside the cutoff.

Every large supported vertex reaches either a first small vertex or a large terminal leaf by following ordinary successors. In the former case the small vertex must be an internal root, since the parent is unique. The chain of large ancestors starts at r>B and grows geometrically in r-1, since p-1>=2(q-1) along each edge p->q; its reciprocal sum is at most 2/B. In the latter case the terminal leaf l>B satisfies l+1=2^h 5^t (h>=1,t>=0) and l=1 mod 3, so h+t is odd. Its chain of ancestors including itself has reciprocal sum <=2/(l-1)<=4/(l+1). Overcounting possible chains is harmless. The entire infinite smooth tail is

    T(B) = 4 sum_{h>=1,t>=0,h+t odd,2^h 5^t>B} 1/(2^h 5^t).

For each t with 2*5^t<=B, start at the first h satisfying the cutoff and parity and sum a geometric series of ratio 1/4. For the remaining t sum the h-series first (2/3 for even t, 1/3 for odd t), then the paired t-series with ratio 1/25. Exactly T(1000)=2303/144000. Thus the entire large-prime reciprocal sum is <= beta=7*2/1000+T=4319/144000. Using product(1+x)<=1/(1-sum x) for nonnegative x with sum<1, the full product satisfies

    prod_{p in P}(1+1/p)
      <= (171798691840000000/91174449403139467)/(1-beta)
       = 24739011624960000000000/12735338267079923890027
       < 1600/819.

But the exact balance requires the product to equal R(a,e)=2^(a+1)/(2^a+1) * 5^e/(5^e+1), increasing in both variables, and R(6,3)=1600/819. Contradiction.

If a=10u for positive odd u, then 41 divides 2^10+1 and hence 2^a+1, forcing 41 into P, impossible for e>=3. Further, 2^20=1 mod 25, and among residues r=0,...,19 only r=10 gives 2^r=-1 mod 25. Therefore 25 cannot divide the source and v5(2^a+1)<=1 for all a>=1,e>=3.

Scope: This improves the previously Lean-checked v5<=2 bound (fork PR #50) in this repeated-five regime and excludes an entire unbounded exponent class. It does not bound a in the remaining classes. No claim of solving or formally submitting H2.

Original H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
