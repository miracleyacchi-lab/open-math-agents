# Erdős 1052 — two-level source cap (2026-12-02 JST)

M conditional paper proof; C exact finite checks; P uncompiled Lean candidates; O original H2 remains open. Target and official assignment unchanged. Start index blob 8081242b52c9be73944b47410aaa35d8b4eaee7e, ledger 327564692a6362b4b2fc722f60eeed818b2122af. Parent snapshot a281424dd2b3c2298ce896065a48a01f50f853e5, blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8; #42923 merged cc913ee9e59872de1983bc519cb412219c9a636f; integrated target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Read signed primitive half report blob a369e420d3f7847e8016839632088ca96e6f57ec and transfer-prefix report blob 2ce332eaa048e7fb6d6ba615feebd55f44cf8c89. Existing K counts not increased.

## Theorem (M)
Assume original H2 and exact positive balance (E), unique ordinary-prime supply (ordinary excludes 2,5). Let R_H(z) count distinct ordinary prime divisors of z exceeding H. Add C_H: R_H(2^a+1)<=1, and if 2^a+1 itself is a prime >5 then R_H(2^a+2)<=1. This is NOT proved for all H2 solutions.

For 3<=H<=2^21, L=floor((H-1)/2), C_H implies
    a<=max(10,L^2+1).
Odd a: a<=L^2; a=2s with s odd: a<=max(10,L); 4|a: a<=L^2+1. No X,e,L(P),K(P), depth or total vertex bound is assumed.

Write a=b*u with b a power of 2, u odd. Factor 2^a+1=prod_(d|u) Phi_(2bd)(2). Each ordinary prime in Q_d=Phi_(2bd)(2) has exact order 2bd: order 2bc with c a proper divisor of d would place the same prime in an earlier packet, contradicting ordinary squarefreeness. Every Q_d>1 since |2-zeta|>1 for each primitive root zeta of order >=2. If b!=2 the source is 5-free. Thus distinct packets have distinct ordinary prime factors >=2bd+1.

Odd-source lemma: for positive odd m with a complete unique ordinary source 2^m+1 (possibly the odd part of a parent's successor), 3 is supplied there; all other primes in its descendant closure are 1 mod3. 3 cannot divide m, and 5 does not divide the source. For each prime q>=5 dividing m, Q=(2^q+1)/3 is squarefree, >1, without factors 3,5. It cannot be prime: if prime, Q=1 mod3 and Q+1 has v2=2 (Q=3 mod8), v5=0 (2^q+4 nonzero mod5), all ordinary child primes are 1 mod3. Therefore Q+1=1 mod3, a contradiction. Q contains two distinct ordinary primes of order 2q. If R_H(2^m+1)<=1, then q<=L. If m composite, its largest proper divisor d=m/q_min must satisfy d<=L: otherwise Q_d and Q_m would give two distinct ordinary primes >H. Since q_min<=d, m<=L^2. Prime m and m=1 also obey the bound.

Apply to odd a directly. For a=2s, s odd>=7, use the earlier signed primitive half theorem (paper input, not new K): Phi_(4s)(2) has two coprime factors >1, each 5-free under the established source-five cap, so two ordinary primes of order 4s=2a. C_H gives a<=L. The cases s=1,3,5 give a<=10.

If 4|a, the exact H2 exclusions of v2(a)=2,...,19 imply b>=2^20. For H<=2^21, b>L. If u>1, Q_1 and Q_u give two distinct ordinary roots >H, contradiction. If u=1 then all roots are ordinary and >H; C_H and squarefreeness force p=2^a+1 prime. Its successor is p+1=2(2^(a-1)+1). The odd part supplies 3, its descendants are smaller than p, and unique supply makes the odd-source lemma applicable to m=a-1 under the second clause of C_H. Thus a-1<=L^2. No conjecture on eventual compositeness of Fermat numbers is used.

## H=91 exact exclusion (M/C)
L=45. General cap 2026. For 4|a this contradicts a>=2^20. For odd a every prime divisor <=45. Exhausted 13 odd prime divisors: q=3 (9 divides source), q=29,41 (59,83 divide source and supply 3), q=37 (1777,25781083 divide source and both supply 7), all other nine q have prime quotient (2^q+1)/3, impossible by the odd-source lemma. Thus a=1, impossible since 3 in P makes total ratio >2. For a=2s odd s, a<=45: all 11 exponents checked by exact binary closure. Six collisions; five unique closures (a,X)=(2,1),(6,1),(10,2),(18,3),(22,4). Apply the earlier published X>=16 transfer-prefix theorem (not rerun here) for original H2; all five excluded. Thus no H2 solution in C_91.

## Verification
Locally executed trial-division audit twice, byte-identical. 13 seed rows, 11 closure rows, all DFS/BFS independently agree; 6 collision rows and 5 unique closures. Result TWO_LEVEL_CAP_FINITE_CERTIFICATES_ACCEPTED. The universal theorem is paper proof, not an extrapolation from these finite checks. Lean/lake unavailable; 2 arithmetic candidates uncompiled, no axiom audit, K increment 0. Local full README blob f8e9b693adbaa4f10d5afdd020e8002838f14a91; audit.py blob 6ea22bfa25ee43d2ca91a9478b7044af8c01477d; detailed verification.json blob 487613b391ffa893f894969ef680340bf209277e; Lean candidate blob 04dce324cda5660387f5f3ede3f139ec45eeb83b. This public report is condensed, not the full original.

## Limitation and policy
C_H is an extra structural condition, not a universal result. No proof that H2 forces it, no general upper bound. H>2^21 also leaves small b and a large odd prime u. Neither X nor a absolute upper bound established. The automation's prompt has been updated to prioritize uniform upper bounds and exclusion of unbounded sequences, preserving cadence, original assignment and shared-ledger constraints. No beat/note/official submission performed.
