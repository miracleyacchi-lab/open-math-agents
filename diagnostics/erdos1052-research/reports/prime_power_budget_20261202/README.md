# Erdős 1052 — pure-forest gap and prime-power budget (2026-12-02)

M=paper proof, C=executed exact tests, P=uncompiled candidate, O=open. Original H2 unchanged and unproved. Start ledger 8263f4208dbd1f68ccf78e36f5e15020323e6096, index dd251686472f75758010a72fb4cc1a36868579e4. Integrated target and verification at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 retrieved (blobs b4cacd7f1dd8fc29de375938c713eb77fdb3a623, ee24362a12ed5cbbbe79c43cde056f109b5d0f9b). Prior representative-cap README readback 0d2c5315da9dd5c906095e866284c52ec2aaeae3; prior local SHA256SUMS and RUN.sh replay succeeded. Earlier pure packet/leaf-packing results give stronger asymptotic bounds in certain odd-e cases; no duplication or historical priority claimed here.

## M: uniform pure-forest bound

For a finite complete forest of distinct ordinary primes excluding 3 (ordinary means not 2 or 5), with unique parent and t_p=v5(p+1)=0, all p=1 mod3 and h_p=v2(p+1) odd. Leaves are distinct Mersenne primes, h>=3. Choose one child per internal vertex to partition into upward paths from leaves. Since every upward label q>=2p-1, the full path product from p is <=(p+1)/(p-1); the tail strictly above p is <=p/(p-1). For p=3 mod5, pure unary steps preserve that residue and have multiplier >=8, while branching has multiplier >=14. By backward induction its tail is <=A(p)=1+1/[7(p-1)]: at minimum unary step q=8p-1 the difference A(p)-(1+1/q)A(q)=3(9p-2)/[7(p-1)(4p-1)(8p-1)]>0; a branch gives unrestricted product <=14p/(14p-2)<A(p).

For leaf7, if 13 absent, minimum next label >=223 (55 composite; branch other child >=19), so path product <=128/111. If 13 present, it is the unary parent; if 103 absent, next >=493 (25,415 composite, branch other child >=19), giving <=152/123. If 103 present it is the unary parent of 13 and 3 mod5; product <=(128/103)A(103)=45760/36771, which dominates both cases. For leaf31, absence of 61 forces next >=433 (247 composite, branch other child >=7), bound 28/27. With 61 but without 487 next >=853 (121 composite, branch other child >=7), bound 224/213. With 487 forced unary parent of 61, unrestricted tail gives <=256/243, dominating the other cases. Leaf127 contributes <=64/63. Other odd h>=13 (511 and 2047 composite), so product over those paths <=1/(1-sum_{h odd>=13}2^(1-h))=3072/3071. Missing paths only decrease product. Hence

    F <= U0 = (45760/36771)(256/243)(64/63)(3072/3071)
      = 767725404160/576249850323 < 4/3.

No limit on vertices or primes assumed.

## M: packet arithmetic

Assume positive exact balance (E), complete unique ordinary supply, a=b u, b=2^v2(a), u odd. For d|u define Q_d=Phi_(2bd)(2), R_d=Q_d/2^(b phi(d)), W_d=v5(Q_d)+sum descendant t, H_d=sum descendant h. The disjoint packet identities give F_d=2^H_d 5^W_d/Q_d, sum W_d=X<=e, prod F_d<2. For c=d/rad(d), x=2^(bc), eps=mu(rad d),

    R_d=prod_{j|rad(d)}(1+x^-j)^mu(rad(d)/j).

Separate j=1; other increments sum <=S=1/[x(x^2-1)]<1/x^2. Thus (1+1/x)^eps(1-S)<=R<=(1+1/x)^eps/(1-S), 1-1/x<R<x/(x-1), sign(R-1)=eps. For eps=+1,d>1 let r=min prime(d), z=x^-r. The j=r factor is inverse and other positive indices >=r+2 have increment sum <=z/(x^2-1)<=z/3. Therefore R/(1+1/x)<=1/[(1+z)(1-z/3)]<1. For d=1 equality R=1+1/x.

If W=0, F=1/R for negative sign or F=2/R for positive sign (integer dyadic normalization, 1<=F<2). Every positive pure packet has F>=4/3, so must contain 3 by the pure gap. At most one globally, none if D2 excludes 3.

Odd a: Q1=3, 3 cannot divide a (9 would divide source), 5 cannot divide a (11 source then 3 again), all prime factors of a>=7. Each d>1 packet excludes 3. A positive packet cannot be pure. Negative squarefree d has x=2 and remaining increment sum<=1/96, so pure F>=95/64>4/3. Negative nonsquarefree d has c>=7 odd. Pure F<x/(x-1) forces each leaf h>c, odd, hence h>=c+2 and path bound F<=1/(1-2/(3x)). But (1+1/x)(1-S)(1-2/(3x))>1 for x>=8: the first and last factors multiply to 1+(x-2)/(3x^2)>=1+1/(4x), and loss <=(1+1/x)S<1/(4x). Contradiction. Every d>1 consumes W>=1:

    tau(a)-1 <= X, Omega(a)<=X, a<=Pplus(a)^X<=Pplus(a)^e.

Even b: q odd prime, d=q^j|u, M=b q^(j-1), x=2^M. For W=0 exact F=(1+1/x)/(1+1/x^q). Leaves h>M and odd; if leaf 2^(M+1)-1 absent, h>=M+3 and F<=1/(1-1/(3x)). Contradiction from (1+1/x)(1-1/(3x))-(1+1/x^3)=(2x-3)(x+1)/(3x^3)>0. Thus W=0 forces that Mersenne leaf and M+1 prime. Take r=min prime factor(b+1), ell=min prime factor(br+1), D_b=max(r-1,ell-1)<=b(b+1). For q!=r, j=1+k(r-1), k>=1, M+1 is a proper multiple of r. For q=r use j=2+k(ell-1), k>=1, with ell. Each such j forces W>=1. If E_q counts these j<=m_q=v_q(u), m_q<=(r-1)(E_q+1) or <=(ell-1)(E_q+1)+1 respectively. For k=omega(u)>=1, the 2^(k-1) positive-sign squarefree packets include at most one with W=0 and are disjoint from selected prime-power packets. Hence X>=sum E_q+2^(k-1)-1 and Omega(u)<=D_b(sum E_q+k)+1<=D_b(X+1)+1. Therefore

    a<=b Pplus(u)^[D_b(X+1)+1].

Here Pplus(1)=1. Applies to both e parities; b and Pplus not independently bounded.

Odd e: prior a=2s and 3 in D5. If 9|s then 109|2^18+1, 11|109+1, 3|11+1, forbidden second supply, so v3(s)<=1 (prior exclusion, rechecked). For other q|s the period ord_3(q)<=2 forces cost at j=1+k ord_3(q), k>=1. For k=omega(s), c=1_(3|s), E=sum selected indices, Omega(s)<=2E+2k-c. All 2^(k-1) positive-sign squarefree packets cost >=1 because D2 excludes3. Thus Omega(s)<=2X-2^k+2k-c<=2X, including s=1 by convention. In particular

    a<=2 Pplus(s)^(2X)<=2 Pplus(s)^(2e).

These are genuine exponent bounds conditional on transfer and largest prime; they do not prove X or Pplus uniformly bounded. If X is bounded in any sequence with odd e and a unbounded, the largest prime factor of s necessarily grows without bound.

## C/P/O: verification

Local audit.py and verify.py were executed twice; outputs byte-identical, bash RUN.sh -> ALL_PRIME_POWER_BUDGET_CERTIFICATES_REPRODUCED. 1005 normalized packets, 360 even prime-power gaps, 106 odd-a packet cases, 35 trial-factored quotients (9 local valid,4 pure F<2), 4960 period certificates, 5000 even/10000 odd-e budget controls. Independent SPF sieve, 1005 normalized packets, 9997 gap tests, 3120 Fermat-period certificates, 78000 multiplicity controls, 17981 candidate pure roots below200000,59 pure trees, all64 disjoint small-root unions and5000 additional disjoint unions. Three known balances outside H2 were controls, not new solutions. Standalone reproduce.py output equals verification.json. No finite calculation substitutes for the universal proof. No Lean/lake executable; four arithmetic candidates uncompiled, no new K or axiom audit. Original H2 and R2 children open, no official submission/assignment/lease/beat/note change.

Full local ZIP erdos1052_prime_power_budget_20261202.zip includes detailed README, both exact source files, standalone verifier, JSON results, Lean candidate, replay script, hashes, pending ledger. SHA256 audit.py c15bf3c4961ec1022c3ea1872587df6edfb86801fb674eb18cf79d7e084ee492; verify.py dc18670c1553f27e1843a93be637217c3071656248f88f7484a80682c1ccece5; result.json 70bfba95582e195b8b3a04dd233e4c80aef066f9684c32c93220da3b3da6e50c; verification.json 08a5b3e4f248abc6caad2ef8ac9691720db162bdb8642e6cb0174b1c16a8f401; reproduce.py fd4092aebbd4edfb16b97e3d6d7be0c117f340efd983709f68e184181ad2dcd0. Detailed local README SHA256 a25c46eb30ca850a72ef0b38ebee4f09844fe24b61263cb13bad52185133a8f8 (this public summary is not byte-identical). Full archive publication is distinct from this report. Next target is bounding X and arbitrarily large prime factors, not further finite multiplicity restrictions alone.
