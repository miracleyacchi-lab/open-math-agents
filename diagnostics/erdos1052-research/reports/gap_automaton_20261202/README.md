# Erdős 1052 — even-run language and exact interval certificates (2026-12-02)

M=paper mathematics; C=exact executed checks; P=uncompiled candidate; O=open. Original H2 and target unchanged. Start ledger c1afebdcb53889ae366875408f7f3088174d3a85. Integrated 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b retrieved. PR #169273 remains open, merged=false, mergeable=false at retrieval; no official acceptance or new K count.

## Scope and inherited cap
Assume original exact H2 balance with e odd. Established a=2s, s odd >=7, 5 not dividing s. Charged Aurifeuillean half A_s^eps=2^s+eps*2^((s+1)/2)+1 has source v5=1, budget W=1+sum of descendant v5(p+1). The uncharged half has budget W_u>=1 and at least two leaves by previous results. X=W+W_u. If charged forest has one leaf, the preceding charged_half_20261202 theorem gives for any W0>=W:

    s <= 2[K+20+sum_(T=2)^W0(g_T-1)]-1, K=bit_length(2*5^W0).

D=5^T, chi(x)=+1 if x=1,4 mod5, else -1 on units. Bad x is an even unit residue not congruent to chi(x) modulo 3. g_T is largest cyclic distance between successive bad residues under doubling mod D, a single unit cycle of length 4*5^(T-1). x=6 is bad for T>=2. Do not apply this cap to even e or a multi-leaf charged forest.

## M: universal even-run language bound
Write x_(i+1)=2x_i-D b_i with b_i in {0,1}. Then x_(i+1) mod2=b_i, chi(x_(i+1))=-chi(x_i). For z_i=x_i chi(x_i) mod3, z_(i+1)=z_i+D b_i chi(x_i) mod3. Nonbad even states have z_i=1. Between two consecutive zero carries in a nonbad state string, intermediate one carries must have even length: the states after the zeros both have z=1; the intermediate alternating increments are a unit mod3 if their number is odd, zero if even.

The number of length-k binary words with all one-runs strictly between zeros even is F_(k+3)-1, F_0=0,F_1=1. All-ones word contributes 1; after the first zero, a length-n suffix consists of tiles 0 and 11, optionally followed by a single 1. It has F_(n+2) possibilities (initial values 1,2; Fibonacci recurrence), and sum over first-zero positions gives the formula. This is an upper language, not an assertion that every word is attainable.

For k=bit_length(D), 2^k>D; the k carries encode floor(2^k*x_0/D), injective on integer 1<=x_0<D. In a maximal g_T-1 nonbad run, max(g_T-1-k,0) starting positions give distinct length-k+1 windows, hence distinct legal words. Thus

    g_T <= k+F_(k+3).

For any positive k without injectivity use g_T <= k+1+ceil(D/2^k)*(F_(k+3)-1). Put phi=(1+sqrt5)/2, alpha=log_2(phi)=0.6942419136... . Since F_n<=phi^(n-1), g_T<=k+phi^3 D^alpha. Summing the inherited cap gives s=O(5^(alpha W))=O(3.0567102507...^W) instead of O(5^W), and W >= log(s)/(alpha log 5)-O(1). If L2=3 then charged has one leaf, so a=O(5^(alpha X)). This does NOT prove g_T=O(T), bounded X, or the absolute H2 cap.

## C: exact interval partitions and finite proof
Generator partitions initial integer residues into cells [lo,hi] with fixed c=floor(2^i*x/D) and a mask of allowed x mod30. Current residue=2^i*x-cD; bad predicate is determined by c, depth parity, and x mod30. Retain units and nonbad states only. Split at ceil(D*(2c+1)/2^(i+1)); child prefixes 2c,2c+1. At <=32 integers continue directly to first bad. Independent verifier partitions CURRENT residues into arithmetic progressions (first,step,count) of step divisible by30, tracks age, stops bad progressions, splits at ceil(D/2) and maps each half by 2x or 2x-D. At <=24 entries advance individually. It checks no run reaches claimed g, and a witness of g-1 good residues. Both partitions exhaust all possible starts, not random sampling. Executed T=2..16. New exact rows T,D,g,witness:

    13 1220703125 90 230017759
    14 6103515625 96 380678659
    15 30517578125 102 23808212791
    16 152587890625 110 123945023327

Earlier T=2..12 maxima reproduced. Implicit total period coverage 152587890620, not individually scanned. Generator 66363147 interval nodes/88555125 direct starts; independent verifier 43436064 progression nodes/242116298 direct starts. Language regressions: 524287 binary words lengths 0..18, 390620 full small-period transitions T=2..8, 43411 good zero-endpoint pairs, 15 bound/witness checks.

For W0=16, K=39, sum(g_T-1)=883, hence s<=1883. Exact 752 odd candidates s>=7,5 not dividing s: 421 mod3 failures, 330 explicit proper-divisor failures, one local prime chain s=11,[397,199],W=3; 938 chain labels; zero unclassified. Previous 428 candidates included, 324 additional. Recheck exact D2 at a=22: roots 397,2113, source 5*397*2113; descendants 199,7,151,19. X=4,Y=9. D5 contains 3, at most 7 other 1 mod6 primes, cannot contain 7,19,13; hence F(D5)<=211681280/136550757<512/315<=2^10/[625(1+5^-e)] for e>=3. Thus no global survivor.

**Conclusion:** original H2 with e odd: charged one leaf implies W>=17; L2=3 implies X>=18; X<=17 implies L2>=4. Not limited to s<=1883, because larger s excluded by the all-exponent descent cap when W<=16. General H2, R2 children, multi-leaf charged cases, unrestricted X and even e remain O.

## Reproduction
Local exact bundle erdos1052_gap_automaton_20261202.zip contains README.md, gap.cpp, verify_gap.cpp, audit.py, verify.py, language_audit.py, both TSV tables, full finite certificate JSON, verification logs, reproduce.py, RUN.sh, uncompiled Lean arithmetic candidate, hashes and pending ledger. Executed bash RUN.sh -> ALL_EVEN_RUN_GAP_CERTIFICATES_REPRODUCED. Initial six-column parser mismatch in adapted verify.py was fixed before acceptance. Standalone reproduce.py also executed successfully. Source SHA256 c7c28e594a21e4560ad6eb4c4ededabda659b0feb6ddeefc445251d95985dbc2; Git blob 2d3a3f5389dc6563fd084d8980fa915cf0c22681; standalone output SHA256 1fbf5d1cfacdd2f9261f3387bedd58de673ab25b2eba741f35a3a8c4e0fe8974. Other source/output SHA256: gap.cpp a7e62db98cf8b19b2894fd2b7df33ad5b2036bc1f2d82610d1f31311aae36bd6, verify_gap.cpp ef2538132f83fe46319fd97f6d7a06d8433b9d07ccca55a541960dba727d9b17, result.json 244421b1d495de038c99911585b32b2fc94274e255819f73c1a3a617c89c65c4, verification.json 35ce80bcdff4f56c5ea3fd0cc89ec38b0ae417c9d6725e4f52410479697c9eb8. Published README is a condensed representation, not byte-identical to local README. No Lean/lake in current runtime; 2 elementary candidates uncompiled, no axiom audit. No assignment/lease/official submission/note/beat change.
