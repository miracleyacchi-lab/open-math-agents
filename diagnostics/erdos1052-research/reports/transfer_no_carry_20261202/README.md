# Erdős 1052 — no-carry transfer splitting and a pure charged-half gap (2026-12-02)

M=paper theorem; C=executed exact arithmetic; P=uncompiled Lean candidate; O=open. Original H2/assignment unchanged. Start ledger a64e9a7172ad8fff70358d34982fbbcc2bf7e59d; index 2fc67640c0391a84fd898e0c352604f87f082548. Integrated target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. Prior complete-prefix verification bf6a586d37f964d4d5cdc581abac225c641e27a4. Local low-X 12 rows rerun in both previous enumerators. No historical priority or additional K counts asserted.

## 1. Scope and exact identities
Positive a,e, finite distinct ordinary primes P other than 2,5, exact balance
    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.
Use complete unique-supply forests D2,D5 and source cap v5(2^a+1)<=2. Put h_p=v2(p+1), t_p=v5(p+1), X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h. Then T2=5^X/2^Y=(1+2^-a)F(D2), T5=2^(Y+1)/5^X=(1+5^-e)F(D5), F(S)=prod(1+1/p). Both >1 and product 2, hence Y=floor(X log2 5)>=2X, Y<=a. Original H2 includes e>=41, 8 not dividing e.

## 2. M: eliminate negative borrowing, both e parities
Assume a=2s=4m+2, s=2m+1. A_±=2^s±2^(m+1)+1 are coprime halves of 2^a+1. For m>=3 both >25, so both have nonempty disjoint ordinary forests. Write H_±=sum h, W_±=v5(A_±)+sum t, R_±=A_±/2^s and U_±=2^(H_±-s)5^W_±=R_± F_±. Then U_+>1, U_->=R_->1/2, U_+ U_-=T2<2, W_++W_-=X.

If U_-<1, W_-=w>=1 since a dyadic power cannot be in (1/2,1); j=s-H_->0, j<1+log2(5^w)<1+3w, so j<=3X. Write delta=1-5^w/2^j. Then 0<delta<=1-R_-=2^-m-2^-s<2^-m. Apply Matveev's real-field multiplicative lower bound (Theorem 2.1 of DOI 10.1016/j.jnt.2020.05.005; Theorem 1 of DOI 10.1007/s11139-025-01306-0) to 2,5 with nonzero exponents -j,w, degree 1, height controls 1,2, B=3X. Unique factorization ensures nonzero. Natural-log constant <1.4*30^5*32*2; ln2>1/2, C=2^33 dominates base-2 constant. ell=bitlength(3X):
    delta>2^(-C(1+ell)), m<C(1+ell),
    a<2^35(1+ell)+2, X<2^34(1+ell)+1.
If X>=2^40, n=bitlength(X)>=41, ell<=n+2, while 2^(n-1)>=2^34(n+3)+1 by induction starting n=41. Contradiction. Thus X<2^40, a<2^41.

For w<=M, use coprime p/q with q>M, |log2(5)-p/q|<1/(2Mq). Then |w log2(5)-j|>1/(2q). Since z=j-w log2(5) in (0,1), concavity gives 1-2^-z>=z/2, so delta>1/(4q). Thus 2^m<4q. Exact rational logarithm certificates use the positive series log((1+t)/(1-t))=2 sum t^(2k+1)/(2k+1) and remainder <=2t^(2N+1)/((2N+1)(1-t^2)). Independent calculations use t=1/3,2/3 and t=1/3,1/9 (log5=2log2+log(5/4)). The three verified reductions:
    M=1099511627775, p/q=4332386572582/1865857337323 => a<=170, X<=85;
    M=85, p/q=339/146 => a<=38, X<=19;
    M=19, p/q=65/28 => a<=26, X<=13.
For w=1..13, j=bitlength(5^w) and delta>=3/128 (w=3). Thus m<=5,a<=22. This implication covers all m>=3 under exact balance, independently of e. Smaller m already have a<=10.

Exclude small a for H2: a=2,6,10,18,22 have unique-supply binary closures with X=1,1,2,3,4 respectively. a=14 reuses 3 (29 and 113 both supply it). Independently recheck X=1..4 for b=2^v2(e) in {1,2,4}: base ordinary forests of (5^b+1)/2 have h totals 2,4,6 and F0=4/3,16/13,320/313. Residual nonempty because e>=41, supply disjoint. Let T=2^(Y+1)/(5^X F0), L=T*5^41/(5^41+1). Final residual F in [L,T). At a prefix F<L with remaining h-budget H>0 the next label p satisfies p>F/(T-F) and p<=floor(H L/(L-F)) by final F<=F(1+1/p)^H<=F/(1-H/p) when p>H; p<=H is automatic. Direct integer scan and trial-factor p,p+1, keeping only available ordinary child roots and excluding base; b=1 requires p=1 mod3 outside base. H=0 needs F/(T-F)=5^e in the correct branch. F>=L,H>0 would be OPEN. All 12 rows exclude, 11 prefixes, 8 prime extensions, max cap 95. Alternative smooth-subset generation verified. This duplicates earlier low-X exclusion only for independent checking, not new results. Thus all H2 a=2 mod4 have U_->=1.

Now U_+>1 and each U<2. W_+=0 would give U_+>=2. W_-=0 would give U_-=1,H_-=s; minus half is 5-free and all t=0. Prior checked no_unary_uncharged_half (UnaryArithmetic.lean blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19) forces >=2 leaves in this half. For a pure Mersenne leaf p=2^h-1, 1+1/p<=F_-=1/R_-, giving 2^-h<=1-R_-<2^-m, h>=m+1. Two leaves cost >s, contradiction. Hence W_+,W_->=1 and both U strictly between 1 and 2 by unique factorization.

## 3. M: no-carry theorem, infinite exclusions
For alpha=log2 5, y(k)=floor(k alpha), f(k)=k alpha-y(k), the bracket forces H_±=s-y(W_±). Therefore
    X=W_++W_-, both positive;
    y(X)=y(W_+)+y(W_-);
    f(X)=f(W_+)+f(W_-).
A positive no-carry split exists iff some 1<=k<X has f(k)<f(X), since f(X-k)=f(X)-f(k) in that case. Thus every strict lower record of f is excluded for H2 with a=2 mod4, no leaf bound and no restriction on e parity. Odd e falls into this branch by K01. Infinitely many records exist by irrationality and pigeonhole approximation: arbitrarily small positive fractional parts occur (if a close multiple is 1-eta, multiply by floor(1/eta)). Exact records through 50000: 1,4,7,10,13,16,19,22,25,28,87,146,789,1432,2075,2718,3361,4004,12655,33961. All later records excluded by the theorem too. Using existing X>=16 yields X>=17,Y>=39,a>=42 in this branch. This is not an absolute upper bound; nonrecord X remain unbounded (e.g. 17=4+13 is an arithmetic no-carry split).

## 4. M: charged-half Wc>=4 for odd e, unrestricted leaves
For odd e, prior a=2s,5 not dividing s, source v5=1 and 3 in D5; all other ordinary primes 1 mod3. T5>4/3, T2<3/2. Let Wc be the charged (5-divisible) half budget, Wu other. No carry implies Wc cannot be 2 or 3, since 25/16,125/64 exceed 3/2. Suppose Wc=1; all ordinary t=0, hence all h odd (mod3 equation). Leaves are Mersenne primes with h>=3 odd. Apart from 7,31,127, h>=13 since 511=7*73 and 2047=23*89. High-leaf bound V=3072/3071 follows from product (1-2^(1-h))^-1 <=1/(1-sum_(h>=13,odd)2^(1-h)). Distinct leaf exponents by distinct primes.

Partition forest into upward paths by choosing one child at each internal node. Every p_next+1>=2p; the product on a path beginning at p is <=(p+1)/(p-1) by telescoping (p_next+1)/p_next<=[(p_next-1)/p_next]*[p/(p-1)]. A continuation beginning at >=r thus costs <=(r+1)/(r-1), also if empty. Forced unary parent-child belongs to the same path.

For m>=16 the target F_c=(5/4)/R_c is between L=2147483648/1718013133 and H=16384/13107 because 1-2^-16<=R_c<=1+2^-16+2^-33. Exhaustive cases:
- 13 absent: continuation of leaf 7 starts >=223 (h=1 gives excluded13, h=3 composite55, h>=5 gives223; branch other child>=19). Other leaves >=31. If 7 absent also, overcounting its path is safe. F_c<=(8/7)(224/222)(16/15)(64/63)V=134217728/107377515<L.
- 13 present: its unique ordinary child is 7. 31 present forces F_c>=(16/13)(32/31)=512/403>H, so 31 absent.
- 103 and 127 present: 103 sole child13, so F_c>=(128/103)(128/127)=16384/13081>H.
- 103 present,127 absent: continuation above 103 starts >=823 (unary h=1 gives205 composite, others h>=3; branch other subtree has high leaf). F_c<=(128/103)(824/822)V=524288/420727<L.
- 103 absent: continuation above 13 starts >=1663 (25,103,415 excluded, h>=7; branching other subtree leaf>=127). If 127 occurs its continuation starts >=3301 (253,1015 composite; h>=5; branch other child >=13 since 7 already supplied by13). Bound also safe when127 absent. F_c<=(16/13)(1664/1662)(128/127)(3302/3300)V=872415232/701800275<L.
All five rational comparisons verified. For 3<=m<16, all 11 odd s>=7 not divisible by5 were exactly factored through charged half and complete closure; either ordinary supply collision, 3 present, or Wc>1. Smaller m excluded by low-X checks. Therefore **Wc>=4 and Wu>=1 for odd e with arbitrary leaf counts**. Previous one-leaf Wc>=17 is stronger only in its narrower scope; not replaced.

## 5. Exact results, reproducibility and limits
Local audit.py repeated byte-identically: 3 rational approximations checked by two log intervals, 250992 relaxed small-m borrow tests, 50000 record checks, 1999000 ordered positive splits (999730 no-carry), 6 small binary closures, 12 low-X rows (11 prefixes, 165 next-label scans,8 prime extensions), 5 exact pure-gap inequalities,11 charged-half closures. Independent verify.py uses separate log expansion, scaled integer record intervals, prime sieve, integer cross-products and alternative smooth-subset enumeration. Output INDEPENDENT_NO_CARRY_AND_PURE_CHARGED_CERTIFICATES_ACCEPTED. bash RUN.sh => ALL_NO_CARRY_CERTIFICATES_REPRODUCED.
Original local exact files SHA256:
- README.md 2f8cad10cd11fba244e5915c675586c1bea030c91cf6528bdcc314a0c722c256
- audit.py 490efdd2633096faeab1c378ce70987a39fbe1bd7c6925c9393e72d16d5beebd
- verify.py 41be9824efcd739ebeac6fc02f921fbf2e0e240eb555696793f8320cac3bdd4b
- result.json f7d0bd497cede827960889ed18ff24af120a6387fb62d63aae57ce7db4454869
- verification.json fddedcd514f5f5fee739b9f92b3bdab0adf64c465bd9115dee1521c2121fb114
- Erdos1052NoCarry.lean 1188f3a74a3e381a7b1126dbadf86cf7ad7f4646aa9042b93b0dcf20fbcc57b0
Published README is a condensed equivalent version. Lean/lake unavailable, 6 elementary candidates uncompiled, no new kernel or axiom audit. Matveev is external paper input, not Lean-verified here. General X and a absolute upper bounds, a odd or 4|a branches, R2 children remain O. No lease, assignment, official submission, beat/note changes. Next investigate simultaneous attainability of normalized half budgets in disjoint forests, beyond adding finite lower exclusions.
