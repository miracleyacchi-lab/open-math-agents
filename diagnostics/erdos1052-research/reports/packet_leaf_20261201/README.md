# Erdős 1052: cyclotomic packets with zero five-budget force Mersenne leaves

Status: paper proof (M), exact regression (C); original H2 remains open. Novelty relative to the most recent shared ledger is unconfirmed because Contents API repeatedly returned 429. Earlier cyclotomic-budget results must be checked before counting this as a new result. This concerns even a only.

## Exact statement
Assume positive integers a,e and a finite set P of distinct primes other than 2,5 satisfy

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.

Write a=2^t s, t>=1, s odd. For each d|s let Q_d=Phi_(2^(t+1)d)(2), c_d=v5(Q_d). The ordinary roots dividing Q_d, together with all their ordinary descendants under p -> prime q|p+1, form a forest P_d. Empty forests are permitted. All the P_d and the five-source forest are mutually disjoint: comparison of ordinary-prime valuations gives unique supply; descent terminates; each root belongs to its unique source factor. Put H_d=sum_{P_d}v2(p+1), V_d=sum_{P_d}v5(p+1), W_d=c_d+V_d, X=sum_{d|s} W_d <= e. Then F(P_d)=2^H_d 5^W_d/Q_d, where F(S)=prod_{p in S}(p+1)/p. Moreover F(P)<2. Call a packet pure iff W_d=0, not merely V_d=0.

Let c=d/rad(d), alpha=2^t c and x=2^alpha. (Here c is not c_d.) Put D=2^t phi(d), R=Q_d/2^D and epsilon=mu(rad(d)).

* If epsilon=+1 and W_d=0, F(P_d)>3/2. Hence at most one such packet exists; if 3 lies outside it, it is impossible. In particular if e is odd there are none, since 3 divides 5^e+1 and has unique supply.
* If epsilon=-1 and W_d=0, P_d contains the exact leaf 2^(alpha+1)-1. In particular this integer must be prime. At most one pure negative packet for each c can exist, because their forced leaves would collide.

Define C_t(s) as the set of divisors c of s/rad(s) for which some d|s has d/rad(d)=c and mu(rad(d))=-1, and 2^(2^t c+1)-1 is prime. Then

    tau(s) <= X + |C_t(s)| + 1_(e even)
           <= X + tau(s/rad(s)) + 1_(e even).

The Mersenne primality condition can be relaxed to primality of the exponent 2^t c+1 to give a more easily computed necessary bound. If s is squarefree, tau(s)<=X+1+1_(e even). For odd e, t=1 by the previously proved parity condition, so squarefree s satisfies 2^omega(s)<=X+1<=e+1. More generally for t=1, s=q^m, q prime congruent to 1 mod 3, c=q^j is 1 mod 3, so 2c+1 is divisible by 3 and >3 whenever j>=1; consequently m+1<=X+1 for odd e. These are budget restrictions, not absolute bounds on a or e.

## Proof
By the cyclotomic product identity, 2^a+1=prod_{d|s} Q_d and Q_d=prod_{k|d}(2^(2^t k)+1)^mu(d/k). The ordinary roots occur exactly once by the balance, so telescoping gives the asserted F(P_d). Also X<=e by comparing the five valuations in the original balance. The exact normalized cyclotomic identity is

    R = prod_{j|rad(d)} (1+x^(-j))^mu(rad(d)/j).

The smallest term j=1 has exponent epsilon; every other index j is odd and >=3. The sum of their positive increments is bounded by S=sum_{j>=3, j odd} x^(-j)=1/[x(x^2-1)]. For any finite collection of nonnegative y_i with sum <=S<1, prod(1+y_i)^(-1)>=prod(1-y_i)>=1-S. This gives the envelope

    (1+1/x)^epsilon (1-S) <= R <= (1+1/x)^epsilon/(1-S).

Since x>=4, S<1/x^2 and S<1/(x+1). For positive epsilon, 1<R<x/(x-1)<=4/3. If pure, F(P_d)=2^(H_d-D)/R lies in [1,2), so H_d-D=1. Thus F(P_d)>3/2. For negative epsilon, 1/2<R<1; purity forces H_d=D, so F=1/R. Inverting the envelope yields

    1+1/(2x) < (1+1/x)(1-S) <= F <= (1+1/x)/(1-S) < x/(x-1).

The lower strict inequality follows from x(x-1)>2; the upper strict inequality follows from S<1/x^2.

In a pure packet every leaf l has l+1=2^h, h>=2. By its factor alone, 1+1/l <= F < x/(x-1), so h>alpha. Primality of 2^h-1 implies h prime. Since alpha is even and >=2, if h=alpha+1 is absent then every leaf exponent is odd and >=alpha+3. Distinct primes give distinct leaf exponents. The Graham telescoping upper bound on the complete forest is

    F <= prod_{leaves l}(l+1)/(l-1) = prod_h (1-2^(1-h))^(-1).

Indeed, for each internal p with children q and multiplier M=2^v2(p+1), the factor M prod_q(q-1)/(p-1) <=1: M(prod_q q - prod_q(q-1))>=2. The roots give factors (r-1)/r<1. Hence the inequality follows by cancellation, without any assumed bound on leaf count. If the required leaf is absent, sum_h 2^(1-h) <= 1/(3x), summing all odd exponents >=alpha+3. Thus F<=3x/(3x-1)<1+1/(2x), a contradiction. This proves forced presence of the exact leaf, not merely existence of a small leaf.

Finally, there are tau(s) packets. Each nonpure one contributes at least one to the integer X. Pure negative packets inject into C_t(s), pure positive packets have the count above. Sum these three counts. No assumptions on the number, size or multiplicity of odd prime factors of a are used in this theorem.

## Audit
Run `python audit.py > result.json` using only the Python standard library. The audit verifies 456 packets (t=1..6, d odd 1..151), 456 independent binomial-product reconstructions, and three genuine ExactData controls (a,e)=(2,1),(6,1),(18,4), outside e>=41. All arithmetic is exact integer/Fraction arithmetic. It checks negative-envelope inequalities, complete successor closure, absence of supply collisions in controls, exact balances, budgets, and forced leaves. Two runs produced identical bytes. These finite checks are regressions, not the proof of the universal statement. No new solution, no finite H2 cutoff, no branch closure asserted.

Lean candidate file contains only the elementary algebraic cores. No Lean/lake executable or pinned mathlib was available; zero new kernel-verified or axiom-audited declarations. No official note, beat, submission or assignment change.
