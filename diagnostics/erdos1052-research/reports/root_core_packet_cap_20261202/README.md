# Erdős 1052 — coupled root cores and leaf-order packet caps (2026-12-02 JST)

M paper proof, C executed exact checks, P uncompiled candidates, O open. Original H2 remains open. This is a condensed publication of the full proof, not a copy of the entire local archive. Start index f0a47c56838072f5e4552ef33503f91536e0be74, ledger 7477664aa70abdfff37ce11a13574570265abe82, preceding report 034ff10411a2e33ac8c48ddfac8a477186456c4b. Parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, integrated target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b rechecked. #42923 merged, #169273 open/unmerged. No change to target, lease, assignment or official submission.

## M1. Elementary coupled exponent caps

Assume original H2, exact positive balance, distinct ordinary supplies and complete source forests D2,D5. Ordinary means odd prime other than 5. Write p+1=2^h*5^t*d with d the ordinary direct child product; a leaf is d=1 and mixed means t>0. Roots are the ordinary primes in the source, not all forest vertices. X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h, X<=e, 2^Y<5^X<2^(Y+1). Let w=v5(2^a+1) and define
- B2=5^w * product(binary roots with d>1);
- M5=product(five roots with d=1,t>0);
- C5=product(five roots with d>1 or t=0).
Then 2^a+1=B2*product(binary leaf roots), 5^e+1=2*C5*M5. For even e the five-source root order has 2-adic valuation>=2, so h=1 and there are no pure leaf roots; C5 is exactly the nonleaf root product. For odd e it also includes pure leaf roots. These core products are not the previous direct-child products D,D_*.

For binary roots ord_p(2) has 2-adic valuation v2(a)+1. If h>=3, p=7 mod8, 2 is a quadratic residue and its order divides odd (p-1)/2, impossible. Thus h<=2. If a even then h=1. Binary leaves with t=0 can only be p=3,h=2, at most once. Otherwise h<=2t. If a even, t>0 and t must be even by mod3 (p=2*5^t-1>3). Thus for H,T the sums of h,t over binary leaf roots, H<=2T+2 and T<=X; if a even H<=T/2. Exact factorization gives
    2^a < B2*2^(5X+2);
    2^a < B2*2^(3X) (a even).
For fixed X<=X0 and log2 B2<=C*a^theta, theta<1, C>=0, this already implies a<max(2(5X0+2)+1,(2C)^(1/(1-theta))+1).

NEW five-source lemma, all e: a mixed leaf root p=2^h*5^t-1 has p=-1 mod5, so (5/p)=1 by quadratic reciprocity. Its even order of 5 divides (p-1)/2, hence 4|p-1 and h=1. Mod3 then forces t even. In Z/pZ, 2=5^(-t), and 5^e=-1, so 2^e=(-1)^t=1. Distinct roots give
    M5 | gcd(5^e+1,2^e-1).
Thus (5/2)^e<2*C5 and 2^e<2*C5. Using X<=e gives the elementary coupled inequalities
    2^a < 2^7 * B2*C5^5,   a<7+log2(B2*C5^5);
    2^a < 2^3 * B2*C5^3 (a even).
No upper bound on X,e,root count,leaf count,depth or exception count assumed. If log2(B2*C5^5)<=C*a^theta with fixed C>=0,0<=theta<1, the previous a>=14 gives a/2< C*a^theta, hence a<(2C)^(1/(1-theta)); C=0 impossible. This is a genuine conditional upper bound, not a claim of the additional condition for all H2. It permits core products exponential in a^theta.

## M/C2. Close entire polynomial-core classes (no finite cutoff assumed)

Since e>=41, C5>5^41/2^42. If B2*C5^5<=a^32, then a^32>5^205/2^210, so a>=318 by 317^32*2^210<=5^205. At 318, 2^311>318^32 and 2*318^32>319^32. The ratio (1+1/a)^32 decreases in a, so induction yields 2^(a-7)>a^32 for EVERY a>=318, contradicting M1. Thus all H2 with B2*C5^5<=a^32 are excluded. If a even and B2*C5^3<=a^21, the corresponding checks 193^21*2^126<=5^123, 2^191>194^21, 2*194^21>195^21 give a>=194 and 2^(a-3)>a^21 for ALL such a. Hence this entire even-a class is also excluded. These six integer comparisons were checked independently; no search over the unknown index is substituted for the induction.

## M3. Subspace-Theorem consequence for five-source mixed leaves

Bugeaud–Corvaja–Zannier, Math. Z. 243 (2003), 79–84, https://doi.org/10.1007/S00209-002-0449-Z (precise statement also in https://arxiv.org/abs/1103.2207 abstract): for fixed multiplicatively independent integers A,B>1 and each eps>0, gcd(A^n-1,B^n-1)<exp(eps*n) for all sufficiently large n. Apply to A=2,B=5,n=2e; M5 divides that gcd. Uniformly along e->infinity, log M5=o(e) and log C5/e->log 5 (natural log). This uses BCZ as an external, non-formalized input and supplies no effective exceptional threshold. Any fixed deficit condition log C5<=(log 5-delta)e, delta>0, thus bounds e and X, and with log2 B2<=C*a^theta, theta<1, M1 bounds a. An effective elementary alternative is log2 C5<=(log2(5/2)-delta)e, implying e<1/delta directly. Neither deficit is established for all H2; the asymptotic is exactly why it is a substantive extra restriction.

## M4. Packet cap with arbitrarily many leaf roots

a=b*u, b=2^v2(a), u odd. For each maximal odd prime power Q=q^j||u write N=bQ,m=N/q,G=(2^N+1)/(2^m+1)>1. Let B_Q=5^v5(G)*product(ordinary p|G with d>1), beta=bitlength(B_Q). Each ordinary factor has exact order 2N (otherwise also divides the denominator, duplicating a source factor). Leaf roots p=2^h*5^t-1 have t>=1 and Q|2^(h-1)*5^t-1. Define mu_b(Q)=least positive t satisfying this congruence with h=1,2 if b=1, h=1 otherwise. For q=5 set mu=infinity since no leaf can occur (p=-1 mod5 but Q|p-1). For b>=2,q!=5, mu=ord_Q(5). This threshold is not a conjectural bound on multiplicative orders.

Write H,T for sums over packet leaf roots and P=product(1-1/(p+1)). Then G=B_Q*2^H*5^T*P, H,T<N, B_Q*5^T odd>1. Distinct roots give distinct (h,t), hence by the geometric sum 1-P<=15/16*5^(-mu)<=5^(-mu), P>1/2 (empty leaves P=1). This is independent of their count. For the two rational products
    Lambda_D=B_Q*2^(H-(N-m))*5^T-1,
    Lambda_E=(2^m+1)*B_Q*2^(H-N)*5^T-1,
both are nonzero by odd coefficient>1. Using G/2^(N-m)=(1+2^-N)/(1+2^-m), obtain
    0<|Lambda_D|<=2(2^-m+5^-mu)<=4*2^(-min(m,mu));
    0<Lambda_E<=2(2^-N+5^-mu)<=4*2^(-min(N,mu)).
The second retains the entire denominator and is needed when j=1.

Apply Matveev's rational multiplicative logarithm bound (Theorem 2.1 in https://doi.org/10.1007/s12188-025-00293-9). At most 3 bases B_Q (or B'=(2^m+1)B_Q), 2,5, exponents bounded by 2N, nonzero products; omit unit bases or zero exponents. Safe natural-log lower bound -2^40*(1+log(2N))*(1+log B), since 1.4*30^6*3^4.5*log2*log5<2^40. With ell=bitlength(2N), bitlength B'<=beta+m+1, log2>1/2, log4<2, combine to get
    min(m,mu)<2^42*(1+ell)*(1+beta);
    min(N,mu)<2^42*(1+ell)*(beta+m+2).
This is a paper result with external Matveev input, not Lean-verified. Neither independent root count nor X bound occurs.

Fix C>=1,0<c<=1,0<=theta<delta<=1/2. For b<=2 assume all maximal Q satisfy beta<=C Q^theta and mu>=c Q^delta. For j=1 m=b<=2 use the second inequality; for j>=2 m>=sqrt(Q) use the first. Both imply Q^(delta-theta)<K(4+log2 Q), K=2^42*(C+4)/c. Set eta=delta-theta and E=ceil(max(16,(4/eta)^2,2*(ceil(log2 K)+1)/eta)). For x=log2 Q>=E, log2(4+x)<=2sqrt(x) and log2 K+2sqrt(x)<eta*x, contradiction. Thus Q<2^E, u|lcm(1,...,2^E-1), a<=2*lcm(1,...,2^E-1). A cap on the index, not merely the count of solutions.

For b>=4 all binary roots are nonleaves (previous result: h=1, a hypothetical p=2*5^t-1 with 5 quadratic residue gives v2(ord_p(2))<=2 by LTE and 2=5^(-t), contradiction). Thus beta>=N-m>=Q, giving Q<=C^(1/(1-theta)) without any order hypothesis. The base source 2^b+1 is 5-free and all nonleaf, bitlength b+1. Additional base-height condition b+1<=C*b^theta bounds b. This is essential when a itself is a power of 2.

Bounded X branch: with X<=X0, H<=2T, T<=X0 and G>2^(N-m-1), get (2/3)Q-1<beta+5X0<=C Q^theta+5X0. For Q>=6(5X0+1), Q/2<C Q^theta. Hence Q<max(6(5X0+1),(2C)^(1/(1-theta)))+1, without mu assumption, all parities (base-height condition as above for b>=4). Again the lcm gives an effective a cap.

For b=2 and q!=5, if r=ord_q(5), v=v_q(5^r-1), LTE yields mu=ord_(q^j)(5)=r*q^max(0,j-v)>= (r/q^v)Q. Thus any fixed finite set of q admits a uniform c. Also a non-Wieferich q (v=1) with j>=2 gives mu>=sqrt(Q). For theta<1/2 the core-height theorem therefore covers even a=2u whose maximal Q either use a fixed finite set of primes or have j>=2 and non-Wieferich q, with no X bound. For b=1 the smaller discrete log solving 2*5^t=1 mod Q may invalidate that order argument. No claim that the missing core/order conditions hold for every a.

## C/P/O. Reproduction and limitations

Primary Python audit and independent Python verifier both reproduced byte-identically (ALL_ROOT_CORE_PACKET_CERTIFICATES_REPRODUCED). 22 eligible packets, 3 rejected for supply collision, 33 root-order certificates, 60 mixed-leaf shapes, 16 five sources, 198 order-lifting checks, 21120 primary gap and 30720 independent cross-product checks. Four binary modular leaf controls (19,499,1249,31249) and two five-source mixed leaves (1249,4,312),(31249,6,868) tested; these are not H2 witnesses. Three actual balances (2,1),(6,1),(18,4) outside H2 are integration controls. The 22 small eligible packets have no mixed binary root leaves, hence separate modular and synthetic controls. Six polynomial exclusion comparisons verified by all three audits. [Published third independent BigInt audit](reproduce.js) executed and read back identically, commit 002d494e0e2ff45ff2a6ca79c534fc972bf83f88, blob 3199c41861f94264a71973d92f9592777da308af. Run node reproduce.js. Primary local Python and full proof are in the original archive, not claimed all published here. Lean/lake unavailable; three elementary arithmetic candidates uncompiled, no new kernel acceptance or axiom audit.

Bounded X: previous fixed-X five-source finiteness is not new. New conditional upper a bounds via binary core height. Uniform core height is O. Unbounded X: conditional coupled core caps, five-core deficit + binary height, or packet heights + threshold caps. Large cores or low-order packets remain O. No proof that all divergent sequences are impossible, no absolute H2 upper bound or R2 child closed. Do not count additional lower-bound-only progress. No official submission or assignment changes.

Original local SHA256: full README a5fb4fd12475a2b615a554c05e28d7f0fdfe17585284966074d22603875ae213; audit.py ad7289226ccbb841aa0dcf5af8e5e59c47d74b371a93743977908b958639f0ec; verify.py 7828db3f679d548b8bd96308471e4103f74fea855df0eb727d167b226574658f; verification.json f6add38b5c9fcbf4b59fa091f9e22ae14aed732c3abc0365ec05947514eec006; independent.json 2dee47e6c26ee711bc8414d91e7cbceeaabf04226fca3b5f99a8b6916c3ebfcf; Lean candidate 4ba8fb21fbd1d88185a2ae57b35425ef356529905b931cf3bfd3463931a0d; RUN.sh d81713824642ffaf5c45868f01072128faf39a353127d281f6a7527ddb22b839. Full original archive retained locally.
