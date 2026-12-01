# Erdős 1052 — signed primitive half factors and root-count bounds (2026-12-01)
M = paper proof; C = exact regressions; P = uncompiled candidate; O = open. Original H2 and assignment unchanged. Start ledger a06dfa0447aac0b7880b965ac459ee53a148d35d; manual report f3c9b8f4a901c87653bd0a237f196db179bf8c81; integrated OddSource.lean e4798c06891e5926a5a23b3a6c1777584f67d57a and AurifeuilleSource.lean bbb6f9ff3a2f929335436990bd55d6959ac4d17e at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. PR #169273 open/unmerged at retrieval. Prior periodic verifier rerun after SHA256 checks, exact JSON match. No re-counting prior K declarations; not asserting historical priority for Aurifeuillean factorization.

## Odd a (M)
Assume exact positive unitary-perfect balance (E), complete source forest D2, root count R2, leaf count L2, X=v5(2^a+1)+sum_D2 v5(p+1). For odd a, 3 is a unique source root, 3 does not divide a, 5 does not divide the source, and all ordinary primes other than 3 are 1 mod3. For p!=3 the complete equation p+1=2^h5^t prod_children implies h+t odd. These are established results, not new.

For each d|a, Q_d=Phi_(2d)(2)=prod_(f|d)(2^f+1)^mu(d/f) is an integer >1. Distinct packets have disjoint ordinary-prime supports by exact supply, Q_1=3, other packets are 3- and 5-free. For squarefree d>1 with k'=omega(d), Q_d=3 mod8 since only f=1 contributes a nonunit residue different from 1. Mod5 the factors are units 3 or 4 as f=1 or 3 mod4. A prime factor 1 mod4 permits pairing divisors with/without it, canceling the Mobius product mod5. If all prime factors are 3 mod4, Q_d=(3/4)^[(-1)^k' 2^(k'-1)] mod5, i.e. 3,4,1 as k'=1,2,>=3. A single-root packet must be prime, then h=2 and t odd, requiring Q_d=-1 mod5. Thus a squarefree single-root packet can occur only for d the product of two distinct primes 3 mod4, and costs at least one unit of X. The earlier OddSource arithmetic applies to the quotient (2^q+1)/3 for any odd q>=3 dividing a, so its one-root exclusion does not require W<=8 (not a new K claim).

Let k=omega(a), k3=count of distinct prime factors 3 mod4. Counting all packets once and adding one more root per nontrivial squarefree packet except at most min(X,binom(k3,2)) gives
    L2 >= R2 >= tau(a)+2^k-1-min(X,binom(k3,2)).   (O1)
No uniform X or R2 bound.

## a=2s, s odd (M): signed primitive factors
For any positive odd d, epsilon=+/-1, set
    A_d^epsilon=2^d+epsilon*2^((d+1)/2)+1
    chi(m)=(-1)^((m^2-1)/8) for odd m
    B_d^epsilon=prod_(f|d)(A_f^(epsilon chi(d/f)))^mu(d/f).
Here A_f^(epsilon chi) denotes the signed half, not exponentiation by a sign. A_d^+ A_d^-=2^(2d)+1, coprime since both odd and difference a power of 2. If f|g odd and p|A_f^eta, put x=2^f,y=2^((f+1)/2). Mod p, x^2=-1 and x+eta*y+1=0. For g/f=1,3,5,7 mod8 substitution gives p|A_g^(eta chi(g/f)). The character chi is multiplicative.

For any odd prime p dividing 2^(2d)+1, ord_p(2)=4f0 for odd f0|d, so p occurs in A_f only when f0|f. It first occurs in a unique sign at f0. LTE gives v_p(2^(2f0*j)+1)=v_p(2^(2f0)+1)+v_p(j) for odd j. Sign coherence implies for fixed epsilon either all f=f0*j in the selected product contain p or none do. In the former case its valuation in B equals sum_(j|n) mu(n/j)[v_p(2^(2f0)+1)+v_p(j)], n=d/f0. The Mobius convolution yields initial valuation for n=1, 1 for n a positive power of p, zero otherwise. Thus both signed primitive factors are positive integers and coprime even without assuming source squarefreeness. They multiply to Phi_(4d)(2) by cyclotomic factorization. For p=5 f0=1, initial sign +, valuation 1, so v5(B_d^epsilon)=1 iff d=1 or a positive power of 5 and epsilon=chi(d), zero otherwise.

For f>=3 odd u=2^((1-f)/2), the normalized half A_f/2^f=1+epsilon*u+u^2/2 lies strictly between 1-u and 1/(1-u), as does its inverse. At f=1 the normalized factor or inverse lies in [2/5,5/2]. The product of 1-2^(-j) over any finite subset of positive j is >1/4: use j=1 and prod(1-x)>=1-sum(x) for remaining finite sum<1/2. Since sum_(f|d) mu(d/f)f=phi(d),
    2^phi(d)/10 < B_d^epsilon < 10*2^phi(d).
For odd d>=5 phi(d)>=4 (1,2,d-2,d-1 distinct units), so both >1. For d=1,3,5 the pairs (minus,plus) are (1,5),(1,13),(5,41).

Under exact (E) with a=2s, established v5(2^(2s)+1)<=2 and LTE exclude 25|s. For each d|s,d>=7, the two coprime factors B exceed 1, contain no 5, and supply distinct ordinary roots, disjoint from all other packets. d=1 supplies none, d=3,5 each supplies one. Hence
    L2 >= R2 >= 2(tau(s)-1)-1_(3|s)-1_(5|s).       (E1)
For odd e, existing a=2s and 5 not dividing s remove the last term. In particular odd q>=7 dividing s forces at least two roots in (4^q+1)/5 without any W bound. q=5 has exceptional pair (5,41); do not apply that conclusion to general even e. The theorem concerns v2(a)=1, not all even a. It strengthens the application of the periodic one-leaf result, not the abstract CAP theorem.

## C/P/O
Actually executed audit.py twice, JSON byte-identical. 500 odd d<1000, 1000 signed factors, 1000 cyclotomic packets, 4220 sign divisibility checks, 403 squarefree congruence cases, 2046 mod4 patterns k<=10. Exact Fraction Mobius product versus independent triangular integer division. Prior periodic ZIP SHA256SUMS and independent verifier reproduced. Finite tests are not the universal proof. Four Lean algebra candidates only, uncompiled (lean/lake not found), no new K/axiom reports. Full local report and source in erdos1052_primitive_halves_20261201.zip. Local source SHA256 2dc1f1021ed7dbfcec85615f0265df3842d96f894cdfacd12df627709b2d17c8; result eef75a3a88e7b88716af9f571de2f8d0b431b4e1dbd8ab0bc8cba779b0b0c39d; Lean 8c883defcfffe6fc83c5083f2a5fae6a49ab4a4b3ca3683f8c66d15e9552d6d7. Published report is condensed from local README, not claimed byte-identical. Original H2, R2 children and uniform R2/L2/X bounds still open. A single arbitrarily large prime odd part is not controlled by tau bounds. No official submission, lease, beat/note, or target change.
