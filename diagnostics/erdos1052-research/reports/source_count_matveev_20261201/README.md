# Erdős 1052 — source-specific vertex-count bound via logarithmic forms
2026-12-01 JST. Research only: original H2 remains open. No change to target or lease.

## Scope
Assume positive integers a,e and a finite set P of distinct primes other than 2,5 satisfying

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p.

Use the previously established unique-supplier forest decomposition P=D2 ⊔ D5. Each source forest contains the roots of its source and all ordinary-prime descendants. Write F_i=prod_{p in D_i}(1+1/p), X=v5(2^a+1)+sum_{D2}v5(p+1), Y=sum_{D5}v2(p+1), N_i=|D_i|. Cancellation gives

    T2=5^X/2^Y=(1+2^(-a))F2,
    T5=2^(Y+1)/5^X=(1+5^(-e))F5.

Both T2,T5>1 and T2*T5=2. Thus X,Y>=1, 2X<=Y<3X, X<=e, Y<=a, N2<=a, N5<=Y. Every vertex of D2 is at most 2^a+1 and every vertex of D5 at most 5^e+1, because each root divides its source and descendants strictly decrease. No restriction on leaves, internal exceptions, or e parity is used here.

## 1. General finite-product estimate
Let b=2 or 5, m>=1, 1<=T<2, and let p_1<...<p_N be distinct integers >=3 with p_i<=b^m+1. Assume T=(1+b^(-m))F_N, F_j=prod_{i<=j}(1+1/p_i), T=2^u 5^v with integers u,v (either sign), not both zero. Let B=max(1,|u|,|v|), U=bit_length(B), d=bit_length(2N+4), H_j=sum_{i<=j} bit_length(p_i), C=10^12, D=1+C(U+1)+d. Here bit_length(k)=floor(log2 k)+1 for positive k, and H_0=0.

**Theorem (paper proof, external Matveev input):**

    1+H_j <= D^j (0<=j<=N),
    m < D^(N+1).

Proof. The positive quantity Lambda_j=T/F_j-1 is nonzero, since F_j<=F_N<T. For j>0 apply the real-field multiplicative version of Matveev's theorem to 2,5,F_j, exponents u,v,-1; discard a zero exponent if necessary. Their logarithmic heights are at most 1,2,H_j+1 respectively, since the numerator and denominator of F_j are bounded by prod(p_i+1) <= 2^H_j. All log absolute values fit these same bounds. With field degree 1, at most 3 logarithms, the constant including A_2 A_5 is less than 5*10^11: use 3^(4.5)<3^5 and 1.4*30^6*3^5*2=496011600000. For j=0 omit F_0=1. With 1+ln B<=1+U and ln2>1/2 this gives

    Lambda_j > 2^(-C(U+1)(1+H_j)).                         (M)

For j<N put G=F_N/F_j. Then G<2, and telescoping its factors yields G-1<=2(N-j)/p_(j+1). The source term b^(-m)G<=2b^(-m)<=3/p_(j+1), since p_(j+1)<=b^m+1, b^m>=2. Therefore Lambda_j<= (2N+3)/p_(j+1). Compare with (M):

    p_(j+1) < (2N+3) 2^(C(U+1)(1+H_j)).

In particular bit_length(p_(j+1))<=C(U+1)(1+H_j)+d. Consequently H_(j+1)+1<=D(H_j+1), giving the claimed induction. At j=N, Lambda_N=b^(-m)<=2^(-m), so (M) gives m<C(U+1)(1+H_N)<=C(U+1)D^N<D^(N+1). No use of primality in this abstract product estimate; primality and unique supply are needed to derive the actual source identities.

## 2. Application to each source
For the binary source choose b=2,m=a,T=T2,(u,v)=(-Y,X). For the five source choose b=5,m=e,T=T5,(u,v)=(Y+1,-X). In both cases all conditions above hold. On the binary side B<=a,N<=a. On the five side B<=3e,N<=3e. For ell=bit_length(m), these give D<=2^42(ell+1) (indeed <=2^41(ell+1) on the binary side). Therefore

    m < [2^42(ell+1)]^(N+1).                              (1)

For N<=N0 set n=N0+1, q=bit_length(n), E=128 n (1+q). If ell>=E, inequality (1) contradicts 2^(ell-1)<=m. Indeed  E+1<=2^(8+2q), so E-1>n(42+8+2q). Thus 2^(E-1) > [2^42(E+1)]^n. The ratio 2^(ell-1)/(ell+1)^n increases for ell>=E: ((ell+2)/(ell+1))^n <= 1/(1-n/(ell+1)) < 2, by the finite binomial/geometric estimate. Hence ell<E, and m<2^E. We obtain the common explicit bound

    N2<=N0 => a < 2^[128(N0+1)(1+bit_length(N0+1))],
    N5<=N0 => e < 2^[128(N0+1)(1+bit_length(N0+1))].

The first conclusion does not assume any bound on e, N5, L, or K. The second does not assume any bound on a, N2, L, or K. The constants are deliberately coarse. This improves the form of a conditional source-specific bound; it does not prove either source count is bounded. It implies N_i >= (1-o(1)) log2(m)/log2 log2(m) as m tends to infinity, using (1). More explicitly, N+1 > (ell-1)/(42+log2(ell+1)).

If we additionally use the existing v5(2^a+1)<=2 theorem, the binary-source root product gives a<6+H_N, hence a<6+D^N. On the five side the root product gives 2e<1+H_N<=D^N, without additional assumptions. These variants need the exact root-product identity, not merely T=(1+b^-m)F_N.

## 3. Limitations and references
The theorem bounds the number of all vertices of one source, NOT merely its number of roots or leaves. It does not prove the uniform N2 cap needed to conclude the original H2. No external Matveev axiom is introduced into Lean; this is paper mathematics. Exact code below checks source controls and arithmetic/constant inequalities, not Matveev itself. No new kernel-checked claims. Historical priority and overlap with not-yet-retrieved separate-chat proofs are not asserted.

Matveev theorem in the multiplicative real-field form: Theorem 2.1 of DOI 10.1016/j.jnt.2020.05.005; also Theorem 1 of DOI 10.1007/s11139-025-01306-0. Source exact balance and partition: https://github.com/miracleyacchi-lab/open-math-agents/commit/2e097d213e8b7e4447bcde38f84bdfc2da48dc40 . Parent #42923 is merged. Shared ledger blob retrieved: 00f00853d74db21eb4651516bdc56d28fea8abb0. Separate-chat R2 local accepted report 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95; public branch still 3fcc99e at this retrieval, so no official acceptance asserted.

Reproduce: python audit.py. Lean is absent in this execution environment; no kernel or axiom audit. The Lean candidate checks only elementary implications from an explicit gap assumption, not the external analytic theorem.
