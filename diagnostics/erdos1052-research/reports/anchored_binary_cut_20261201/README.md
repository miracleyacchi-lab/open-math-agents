# Erdős 1052 — prime-3 anchor and grouped binary signed-cut bound (2026-12-01)

**M** paper proof, **C** executed integer regressions, **P** uncompiled Lean arithmetic candidates, **O** original H2 remains open. Target and lease unchanged. Start ledger blob de4a62e07ca6dffc0adb5ddf8107cd00671411db, index b8b8c9452c8505614e947e80d4aae9205983443b. The exact target and integrated verification were retrieved at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 (target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b); phase9 verification d7e84331fd984b7d8a7dbba8f046acd7cce6102a. Existing 22/72 and 66/293 counts are not new. Manual §18 cyclotomic/order budget and previous Matveev bound are not re-proved. Prior local binary_signed_cut_20261201 left an apparent exceptional cut for even a and w=0; this note eliminates that obstacle.

## 1. Exact hypotheses
Positive integers a,e, finite set P of distinct primes excluding 2,5, exact balance
```
(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.
```
Use the complete disjoint source forests D2,D5 from unique ordinary prime supply. For p in D2 set h_p=v2(p+1)>=1, t_p=v5(p+1)>=0, M_p=2^h_p 5^t_p, p=M_p prod_children q-1. Set w=v5(2^a+1), X=w+sum_D2 t_p, Y=sum_D5 v2(p+1), N=|D2|. Existing exact identities:
```
5^w prod_binary_roots p=2^a+1,
sum_D2 h_p=a-Y,
2^Y<5^X<2^(Y+1).
```
Thus X>=1,Y>=2. Include empty D2 (a=Y).

## 2. Nondegeneracy for every threshold T>=3
Replace all multipliers with h_p>=T by zero and evaluate the same forest recursively; cut value=-1. R_T is the signed root product, A_T is the retained nodes visible from roots without crossing cuts. All signed values are odd, nonzero, and congruent to actual values modulo 2^T. A retained vertex with one child of absolute signed value >=3 has |value|>=5, since its multiplier is >=2 and all other child values are odd nonzero.

If w>0, 5^w R_T cannot be 1. If w=0 and a odd, 3 is an actual binary root, retained at T>=3 (h_3=2,t_3=0), and |R_T|>=3. If w=0 and a even, each binary root p divides 2^a+1, so -1 is a square mod p, p=1 mod4 and h_p=1. Their product is 2 mod3, none is 3, so some root p=2 mod3. Its child 3 exists by complete ordinary supply. This root and its child are retained for every T>=3, hence |R_T|>=5. Therefore 5^w R_T !=1 for T>=3 without any additional case hypothesis. R_2=1 is not ruled out, but T<=2 needs no nondegeneracy for the bound. The purported exceptional multi-parent high-valuation frontier in the earlier local signed-cut argument is impossible; the prime 3 forces a low cut-child valuation or a nondegenerate cut.

## 3. Grouped valuation bound
For T<=a, the congruence implies 2^T divides 5^w R_T-1. By induction over visible retained subtrees, |R_T|<=prod_A(M_p+1)<=2^(sum_A h+|A|)5^(sum_A t). If T>=3, nondegeneracy gives
```
2^T <= |5^w R_T-1|
     <= 5^X 2^(sum_A h+|A|)+1
     <= 2^(Y+1+sum_A h+|A|).
```
Use integer 5^X<=2^(Y+1)-1. For T=1,2 the resulting inequality T<=Y+1+sum_A h+|A| holds directly.

Let d_1<...<d_r be distinct local h values and m_j>0 their multiplicities. S_j=sum_{i<=j}m_i d_i, K_j=sum_{i<=j}m_i, S_0=K_0=0. Every d_j<=a, and at T=d_j all visible retained h are smaller. Thus d_j<=Y+1+S_{j-1}+K_{j-1}. With B_j=S_j+K_j+Y+2, B_j=B_{j-1}+m_j(d_j+1)<=(m_j+1)B_{j-1}. Consequently
```
a+N+2 <= (Y+2) prod_j(m_j+1) <= (Y+2)2^N.
```
This includes N=0 with empty product=1. If r>=1, AM-GM gives N>=r[((a+2)/(Y+2))^(1/r)-1]. For bounded X hence Y, N>=log2(a)-O(1); for fixed r as well, N=Omega(a^(1/r)). More generally X<=a^(1-delta) forces N>=delta log2(a)-O(1). No leaf, exceptional-node count, parity, transcendence or source-five cap assumption. Neither Y,N nor r is proved bounded; original H2 remains open. Matveev remains useful for the conditional N-only cap with no control on Y.

## 4. C: actual local exact tests
Standard-library audit.py executed twice, identical verification.json. Trial division over 1<=a<=32: 6 binary sources with unique ordinary supply, 59 cut thresholds, 5 source-only necessary transfer-compatible controls. Actual balance controls (a,e)=(2,1),(6,1),(18,4), all outside e>=41. The first run found a mistaken N>0 requirement in the *test* for (2,1); this was removed, and the successful theorem/test includes empty D2. 28,000 signed cuts with root or direct-child 3 anchor, recursive evaluation checked against independent bottom-up evaluation; synthetic labels need not be prime. 10,000 grouped recurrence tests, 9,825 strictly stronger grouped bound than (Y+2)2^N.

```
ANCHORED_BINARY_CUT_EXACT_CONTROLS_ACCEPTED
source_exponents_tested=32
unique_supply_sources=6
source_only_cuts=59
transfer_compatible_sources=5
synthetic_anchor_cuts=28000
group_recurrences=10000
strict_improvements=9825
```

Local ZIP erdos1052_anchored_binary_cut_20261201.zip contains full README.md, audit.py, verification.json, Erdos1052AnchoredBinaryCut.lean, SHA256SUMS. Local hashes:
```
4a5a339db40c602a7bed4f1fc34d8e75e7547aad0c9279597a4dc3ff246e0243 README.md
2de51ca515836a1bd8af09a5b7e578e22eeffac09e1b7eabedf21c62bed0d123 audit.py
58f283eab9a7ace7b121a7dab04d0fd112d48c16f93d2c873e23d98ffc008ef9 verification.json
edff042d82be6cffb8d64f281a7a27547798975204ba8d04b1ae609e8fbda0c5 Erdos1052AnchoredBinaryCut.lean
```
This published summary is a separate representation from the local README. The ZIP and audit source are not represented as uploaded just by publishing this summary.

## 5. P/O and next step
Lean/lake unavailable in current runtime. The two arithmetic candidates signed_anchor_step, grouped_step were written without new axioms or sorry, but are uncompiled and have no axiom report. No additional kernel-accepted declarations. No official submission, lease, beat, note or target change. Absolute a bound, R2 children and uniform X,N,r bounds remain open. Next combine grouped local valuation distribution with complete cyclotomic source conditions, rather than indefinitely adding congruence exclusions.
