# Erdős 1052 — global product budget for cyclotomic packets (2026-12-01 JST)

**Status:** paper proof + exact finite arithmetic certificate; original H2 remains open. Novelty relative to current parallel research is unconfirmed: GitHub latest ledger, upstream PR and R2 retrieval failed (429/timeout; raw public fallback failed). Do not assign new IDs or add to checked Lean declaration counts before reconciliation.

## Definitions and applicability

Assume positive integers a,e and a finite set P of distinct primes other than 2,5 satisfying

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p.

Here e is odd and a=2s with s odd (the already established parity restriction in the original H2). For every d|s put Q_d=Phi_(4d)(2). Ordinary roots of Q_d and all descendants under p -> ordinary primes q|p+1 form P_d. By ordinary-prime valuations in the balance, the packets and the five-source forest have disjoint supports and each ordinary factor is supplied exactly once. Define

    H_d=sum_{p in P_d} v2(p+1), W_d=v5(Q_d)+sum_{p in P_d} v5(p+1),
    X=sum_{d|s} W_d <= e,
    F_d=prod_{p in P_d}(p+1)/p = 2^H_d 5^W_d/Q_d.

The five-source forest contains 3 (3|5^e+1). Since F(P)<2, all F_d>=1 and **prod_{d|s} F_d <3/2**. No bound on the number or sizes of vertices, leaves, or prime factors is assumed. All conclusions are for the odd-e branch only.

## Normalized intervals

Let c=d/rad(d), x=4^c, epsilon=mu(rad(d)), D=2 phi(d), R_d=Q_d/2^D. Möbius inversion gives

    R_d=prod_{j|rad(d)} (1+x^(-j))^mu(rad(d)/j).

Separate the j=1 factor. The sum of all other increments is at most S=1/[x(x^2-1)]. The elementary product bound prod(1-y_i)>=1-sum y_i gives

    (1+1/x)^epsilon (1-S) <= R_d <= (1+1/x)^epsilon/(1-S).

In particular, for positive sign 1<R_d<x/(x-1); for negative sign 1-1/x<R_d<1. For squarefree negative d, x=4 so 59/75<=R_d<=48/59. For nontrivial squarefree positive d, with r its least prime divisor and y=4^r>=64, separate j=1 and j=r as well. Then R_d=(5/4)/(1+1/y)*E, where 1-1/(15y)<=E<=1/(1-1/(15y)). Hence 959/780<=R_d<5/4. For nonsquarefree d, c>=3, x>=64.

The following rational intervals are therefore necessary (sf_pos excludes d=1):

| class | lower R | upper R | baseline cost b |
|---|---:|---:|---:|
| sf_neg | 59/75 | 48/59 | 27 |
| sf_pos | 959/780 | 5/4 | 32 |
| ns_neg | 63/64 | 1 | 31 |
| ns_pos | 1 (strict) | 64/63 | 28 |

Baselines are chosen for a finite deficit argument; not unconditional lower bounds for every individual packet.

## Deficit certificate

Write n=2^(H_d-D)5^W_d. Since F_d=n/R_d, each possible n must be between the indicated lower endpoint (strict for ns_pos) and 3/2 times the upper endpoint (strict). When W_d<b, enumerate the integers h with n=2^h5^W_d in that interval. The h range [-3W_d-10,2] is sufficient: 5^w<=8^w implies smaller h gives n<1/1024, and h>=3 gives n>=8. Thus the enumeration is finite and covers all h, even though a and e are unrestricted.

Exclude sf_pos W=1 and ns_neg W=0 from the deficit certificate; their count is handled separately below. For all remaining possible (class,W<b) there are exactly 68 rows. Every row has a rational lower factor f=n/upper(R) satisfying

    F_d >= f >= (627/625)^(b-W).

The complete enumeration and each comparison are checked using Fraction in audit.py, independently by direct bounded h enumeration and by scaling 5^w by powers of 2. For example sf_neg budgets 1,2,4,5 are impossible, whereas W=3 has F_d>= (125/128)/(48/59). These are exact necessary conditions, not a factorization search.

Let J be the sum of deficits b-W over all nonexempt packets with W<b, counting any packet with W>=b as zero. The global product bound implies (627/625)^J<3/2. Since (627/625)^127>3/2, J<=126.

For an exact improvement, set dp[0]=1. For 1<=j<=126 define dp[j] as the minimum of dp[j-s]*f over the 68 rows (saving s=b-W) with s<=j and a defined previous entry; an empty minimum is undefined. This recurrence covers every finite multiset of rows by induction, removing one row at a time. Since every packet has F>=1, every actual deficit multiset must have dp[J]<3/2. Exact comparisons at j=124,125,126 give dp[j]>=3/2. Consequently

    **J<=123.**

A second unbounded knapsack implementation (iterate item types, update savings in ascending order) gives exactly the same dp table. The relaxed maximum 123 is attained in the arithmetic relaxation by 41 copies of the sf_pos W=29 row; this is NOT a construction of a prime forest. This is a total global deficit bound, independent of the number of packets.

## Exempt packet counts

Use the preceding local packet-leaf and one-budget-packet proofs, summarized here for clarity; their overlap with latest hand research has not yet been checked.

* d=1 has Q_1=5, W_1=1, F_1=1. For a pure (W=0) negative packet, the normalized interval forces H=D and 1+1/(2x)<F_d<x/(x-1). Its leaves are Mersenne primes 2^h-1; the upper bound requires h>2c. Without the leaf 2^(2c+1)-1, all exponents are odd and >=2c+3. The Graham bound F_d<=prod_leaves(1-2/(p+1))^(-1) is then <=1/(1-1/(3x))<1+1/(2x), a contradiction. Unique supply implies at most one pure negative packet for each c. Thus among nonsquarefree negative packets at most Z=tau(s/rad(s))-1 are pure; one may replace Z by the number of divisors c>1 of s/rad(s) for which 2c+1 is prime (or for which 2^(2c+1)-1 is prime). Among squarefree negative packets at most one is pure. These bounds are upper capacities, not existence statements.
* Nontrivial positive squarefree W=1 requires F_d=(1+1/y)/E, so 1+9/(10y)<F_d<1+11/(10y), y=4^r. Its pure leaves must have odd h>=2r+1, and there is at most one mixed leaf with t=1, even h>=2r-2. This uses that 3 is absent from each binary packet. If neither A_r=2^(2r+1)-1 nor B_r=5*2^(2r-2)-1 is a leaf, Graham's bound gives F_d<=1/(1-11/(15y)), contradicting the lower bound. Both leaves would give F_d>1+13/(10y), contradicting the upper bound. Thus exactly one is forced, and the capacity for each minimum prime r is at most two. For k=omega(s)>=2, order its distinct primes r_i; the capacity C is at most sum_{i=1}^{k-1} min(2^(k-i-1),2)=2k-3. It may be decreased using certified compositeness of A_r,B_r. For k=1 take C=0. The argument covers squarefree divisors even if s has repeated prime factors.

Graham's bound used here follows by multiplying the internal corrections M(p) prod_child(q-1)/(p-1)<=1 and the root corrections (r-1)/r<1, leaving the leaf factors; no extra graph hypothesis beyond the complete unique-supplier forest is used.

## Consequences for arbitrary odd s

For k>=1 let N=2^(k-1), T_- and T_+ be the numbers of divisors d|s with mu(rad(d))=-1 and +1. There are N squarefree negative packets and N-1 nontrivial squarefree positive ones. Thus

    X >= 1+27N+32(N-1)+31(T_--N)+28(T_+-N)-31C-31Z-123.       (A)

This follows by charging every packet its baseline, subtracting at most 31 per exempt low-cost packet, and subtracting at most 123 total for every other deficit. For positive W=1 the saving is 32-1=31; for negative nonsquarefree W=0 it is 31-0=31. If a cost exceeds baseline, dropping the excess preserves a lower bound.

The squarefree subset alone gives, for k>=2,

    X >= 59*2^(k-1)-62k-61.                                   (B)

In particular (B) is valid whether s is squarefree or not. It improves the prior X>=2^(k+1)-2k for k>=4. Example k=4: 163 versus 24. For s=q^m, q prime=1 mod 3, Z=0 since 2q^j+1 is composite for j>=1. Formula (A) then yields X>=31m-126. These are lower bounds on X<=e, not upper bounds on a/e.

## Finite refinement with exact packet counts

For k=2..10 the bounded-count DP in audit.py applies the same exact table but permits at most N negative squarefree packets (of which at most one W=0). It replaces exactly C positive nontrivial squarefree packets by hypothetical W=1 of abundance factor 1, and allows at most N-1-C other positive packets. This is a relaxation: replacing extra positives by cost 1 and factor 1 can only increase deficits and reduce the product; all actual nontrivial positive costs are >=1. Each group DP permits at most the indicated number of rows, with unused positions representing W>=baseline (factor lower bound 1). The W=0 negative row is added at most once, consuming a position. Combine the two tables, only permitting total deficit<=123 and product<3/2. This bound of 123 is safe even after replacing positives: the remaining rows form a submultiset satisfying the same product constraint. The exact lower bounds on X are respectively

    k:    2   3    4    5     6     7     8      9      10
    X:    5  58  226  618  1479  3281  6995  14485  29527

They cover all s with those numbers of distinct factors. In particular, for odd e in [41,57], k<=2. This is not a finite search over a/e and does not exclude all k<=2 cases. The arithmetic relaxation need not be sharp for actual unitary-perfect numbers.

## Reproduction and status

Run `python audit.py > result.json` with standard library only. Both executions in this run were byte-identical. The two enumeration procedures agree on all rows; the two unbounded DP tables agree exactly; bounded-count refinement is a separate DP, not independently implemented. `Erdos1052GlobalBudgetArithmetic.lean` contains uncompiled elementary arithmetic candidates only; no Lean/lake/pinned Mathlib found, no new kernel audit or axiom report. No changes to official target, lease, submission, or notes. Original H2, the unconditional upper bound on a, and the even-e branch remain open. Next investigate tying the global transfer X to a uniform upper bound or forcing a contradiction for k=1,2; avoid merely increasing finite exponent exclusions. All past pending ledger appends must be checked against the latest shared ledger before incorporation.
