# Erdős 1052 — charged Aurifeuillean half: periodic descent and three-leaf exclusion
2026-12-02 JST. M=paper theorem, C=executed exact certificates, P=uncompiled Lean candidate, O=open. Original H2 unchanged and open. Start ledger a06dfa0447aac0b7880b965ac459ee53a148d35d. Previous primitive-halves published report readback a369e420d3f7847e8016839632088ca96e6f57ec, its local hash audit and Python output reproduced. Integrated UnaryArithmetic.lean blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19 at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 supplies the previously checked no_unary_uncharged_half theorem. PR #169273 retrieved open, merged=false. No increment of K counts.

## 1. Scope
Positive a,e, exact unitary-perfect balance (E), finite distinct ordinary primes P excluding 2,5, unique ordinary supply, complete disjoint D2,D5. Assume e odd, so established a=2s, s odd, 5 not dividing s, v5(2^a+1)=1, 3 is a D5 root and every other ordinary prime is 1 mod3. X=v5(2^a+1)+sum_D2 t_p, Y=sum_D5 h_p, h_p=v2(p+1), t_p=v5(p+1). Existing 2^Y<5^X<2^(Y+1), sum_D2 h_p=a-Y, F(D5)=2^(Y+1)/(5^X(1+5^(-e))), where F(S)=prod_S(1+1/p).

For original H2, s>=7: s=1,3 have fewer than 3 binary leaves, s=5 is excluded. Put m=(s-1)/2. Coprime halves A_s^eps=2^s+eps*2^(m+1)+1=2^(m+1)(2^m+eps)+1 multiply to 2^a+1. Exactly one contains 5 once (charged); its complete ordinary forest has budget W=1+sum t. Other half is 5-free at the source, budget W_u=sum t. X=W+W_u. Both forests nonempty. Prior integrated no_unary_uncharged_half rules out one leaf in the uncharged forest, since one leaf entails one root and unary ordinary closure.

## 2. M: all-exponent cap for the charged one-leaf case
Assume charged forest has one leaf. A=2^m+eps, positive, coprime to 5, and p0=(A2^(m+1)+1)/5 is a prime. The forced chain p_i+1=2^h_i 5^t_i p_(i+1), terminal 1, has H_i=sum previous h, T_i=1+sum previous t, M_i=2^H_i5^T_i, S_i=sum previous M. Then M_i p_i=2^(m+1)A+1+S_i and S_i<=M_i-5. For n=m+1-H_i>0 and D=5^T_i,
    D p_i=A2^n+R, R=(1+S_i)/2^H_i integral, 0<R<D.
Writing x=A2^n mod D gives R=D-x. If 2^n>2D, h_i=v2(R+D)<n. Every skipped exponent n-j (0<j<h_i) has residual (R+D)/2^j, even in (0,D), as is seen by reducing modulo D. Hence an odd residual is never skipped, including at charge transitions.

Define chi5(x)=+1 for x=1,4 mod5 and -1 for x=2,3 mod5. At initial n=m+1, A2^n=1 mod3 (raw half 5p0, p0=1 mod3) and x=4 mod5. Incrementing n flips both signs, so A2^n=chi5(x) mod3 at every state. A prime vertex requires x even and x=chi5(x) mod3. Bad units are even x failing this equality. For T>=2, x=6 is bad. The LTE identity v5(2^(4k)-1)=1+v5(k) gives ord_(5^T)(2)=4*5^(T-1); thus every unit is visited. Let g_T be the maximum cyclic gap between bad positions; independent of phase A, unchanged by reversal. Bad exponents cannot be visited or skipped.

For T=1 use A2^n=19 mod25 once per 20 exponents; then x=4,R=1,h=1, p_i+1=(A2^n+6)/5 divisible by 5. Such an exponent must be visited and must end the T=1 block, so its length is <=20. For W0>=W, K=bit_length(2*5^W0). High steps starting n>K partition the integers K+1..m+1 into intervals max(K,n-h_i)<n'<=n, each assigned to current T. The terminal 1 cannot have n>K, since Dp_i=A2^n+R>D. T nondecreasing makes each T interval consecutive. Hence
    s <= 2[K+20+sum_(T=2)^W0(g_T-1)]-1
      <= 2[5^W0+K+16-W0]-1.
Valid for all fixed W0, no bound on prime labels or chain length assumed. Empirical small g_T are not an asserted O(T) theorem.

## 3. M: uncharged half consumes positive budget
If W_u=0, F_u=2^H/A_s^eps<3/2 because 3 belongs to the other source. Plus half satisfies 2^s<A_s^+<(4/3)2^s, forcing H>=s+1 and contradiction. Minus half satisfies 2^(s-1)<A_s^-<2^s, forcing H=s. Every pure Mersenne leaf 2^h-1 satisfies (1-2^-h)^(-1)<=F_u, hence 2^-h<=2^-m-2^-s<2^-m. Thus h>=m+1, and two leaves would cost at least 2m+2>s=H, contrary to the existing uncharged two-leaf lower bound. Therefore W_u>=1.

## 4. C: exact finite classification up to W0=12 and final global exclusion
C++17 exact cycle scan forward and inverse doubling gave identical rows T,D,period,bad_count,gap:
```
2 25 20 6 9
3 125 100 32 16
4 625 500 166 26
5 3125 2500 832 32
6 15625 12500 4166 40
7 78125 62500 20832 47
8 390625 312500 104166 50
9 1953125 1562500 520832 54
10 9765625 7812500 2604166 73
11 48828125 39062500 13020832 74
12 244140625 195312500 65104166 79
```
244140620 residues in each direction. K=29, s<=1075. All 428 odd s>=7 in range, 5 not dividing s: 238 mod3 failures, 189 explicit proper-divisor failures, only one locally valid prime chain s=11,[397,199],W=3. 528 chain vertices; independent exact Python verifier, no probable-prime acceptance, generator output reproduced byte-identical.

s=11 means a=22 and full D2 is forced:
    2^22+1=5*397*2113;
    397+1=2*199; 199+1=8*25;
    2113+1=2*7*151; 151+1=8*19;
    7+1=8; 19+1=4*5.
All six labels trial-division prime. H2-side transfer X=4,Y=9. D5 contains 3 (h=2), at most seven other primes. They are 1 mod6, cannot be 7 or 19 by disjointness, nor 13 since 7|13+1. Consequently their sorted labels are >=31,37,...,67, even allowing composite comparison labels. Thus
    F(D5) <= (4/3)prod_(i=0)^6 (32+6i)/(31+6i)
          = 211681280/136550757 < 512/315
          <= 2^10/[5^4(1+5^(-e))]  (e>=3),
contradiction.

## 5. Consequences
For odd e in original H2, charged one leaf implies W>=13. Uncharged has >=2 leaves and W_u>=1. Therefore
    L2=3 => X>=14,
    X<=13 => L2>=4.
L2=3 also implies charged one leaf; use W0=X-1 to obtain
    a <= 4[5^(X-1)+bit_length(2*5^(X-1))+17-X]-2.
This is a source-specific cap for fixed X in the three-leaf case, not an absolute cap. Neither multi-leaf charged forests nor unrestricted X nor even e is controlled.

## 6. Reproducibility
Local exact archive erdos1052_charged_half_20261202.zip includes complete proof, periods.cpp, audit.py, verify.py, periods.tsv, periods_reverse.tsv, result.json (all certificates), verification.json, RUN.sh, SHA256SUMS, two uncompiled Lean candidates and ledger delta. Executed bash RUN.sh after building archive files, reproducing both full cycle scans, generator and verifier, final ALL_CHARGED_HALF_CERTIFICATES_REPRODUCED. SHA256 of exact local sources:
- periods.cpp f050ad98cca1a247c48d023306a018c4d7a5f8afc4143707be655c85080f5e0f
- audit.py ef4462e2bf97a557fee96a05baaf2365665d7551c608767579c2f1b6c52cc165
- verify.py e4432d6ddaccce7827535b6b081565bc14cf9697eeb55d0038e88900b49b1211
- period TSV (both) 5f4bb1eab47abdac21eb9b86f64c5735bb1b0e4c99e9a1a9b569bfb1bcdd490d
- result.json f370966b5dfddf95e3d2813adc459e4fe09435032e3bfc372920ca73bd67f01a
- verification.json 2e7318e00ec1705b456eaa11bd175f7ef802f52d18387cbe4f48ca7bb3a76911

The published README is a condensed representation, not a claim that all archive bytes are already pushed. Lean/lake unavailable, no new kernel or axiom audit. Original H2 and R2 children remain O, no official submission or assignment change.
