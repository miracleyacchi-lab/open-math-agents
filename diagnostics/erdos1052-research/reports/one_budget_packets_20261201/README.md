# Erdős 1052 — one-five-budget packets and forced leaf collisions

2026-12-01 JST. Status M (paper proof), C (exact regressions), P (uncompiled Lean arithmetic). Original H2 remains open. Latest shared ledger and parent PR could not be retrieved in this run (GitHub HTTP 429/timeouts; public-web fallback also unavailable). Novelty relative to parallel research is unconfirmed. No new checked declaration counted. The exact target remains Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.

## 1. Hypotheses and notation

Assume a,e>0, a finite set P of distinct primes other than 2,5, and the exact balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.

In this note e is odd and a=2s with s odd (the latter follows from the previously checked odd-e parity theorem for the original H2). No conclusion about the even-e cases is intended.

For each d|s, write Q_d=Phi_(4d)(2), D_d=2 phi(d), R_d=Q_d/2^D_d. All ordinary prime factors of Q_d and their complete descendants form P_d. Source/successor ordinary prime valuations in the exact balance are exactly one, so all these forests and the five-source forest are disjoint, and every ordinary prime has its unique supplier. Define

    H_d=sum_{p in P_d}v2(p+1), W_d=v5(Q_d)+sum_{p in P_d}v5(p+1),
    X=sum_{d|s}W_d<=e, F_d=prod_{p in P_d}(1+1/p)=2^(H_d-D_d)5^W_d/R_d.

Because 3 divides 5^e+1, the five-source forest contains 3 and none of the binary packets does. The complete product F(P)<2 gives 1<=F_d<3/2. Every leaf of P_d has p+1=2^h5^t, h>=1, t>=0. If t=0 then h is an odd prime (h=2 would give the absent 3); if t=1 then h is even, since odd h gives p divisible by 3. The Graham identity yields F_d<=prod_leaves(1-2/(p+1))^(-1). This follows by telescoping: each internal multiplier M times prod_children(q-1)/(p-1) is <=1 and each root correction (p-1)/p is <=1. Distinct leaves have distinct labels. For any finite collection 0<=y_i<1 with sum<=S<1, prod(1-y_i)>=1-S and prod(1+y_i)<=1/(1-S).

## 2. Squarefree negative packets cannot have budget one

For squarefree d, R_d=prod_{j|d}(1+4^(-j))^mu(d/j). The sign at j=1 is epsilon=mu(d). All other indices are odd >=3, and sum_{odd j>=3}4^(-j)=1/60. Thus

    (5/4)^epsilon*(59/60)<=R_d<=(5/4)^epsilon*(60/59).

If epsilon=-1, 59/75<=R_d<=48/59. For W_d=1 the numerator 2^(H_d-D_d)*5 is either <=5/8 or >=5/4. The first gives F_d<1; the second gives F_d>=295/192>3/2. Both are impossible. Hence W_d=0 or W_d>=2.

A negative squarefree packet with W_d=0 has H_d=D_d and F_d=1/R_d>=59/48. If it lacks leaf 7, all leaves have odd exponent h>=5, so F_d<=1/(1-1/12)=12/11<59/48. Hence it contains 7, and at most one negative squarefree packet in a solution is pure. Positive squarefree packets cannot have W_d=0: R_d>1, R_d<=75/59<4/3, so H_d-D_d>=1 implies F_d>3/2. Q_1=5, P_1 empty, W_1=1 exactly.

## 3. Positive nonempty squarefree packets with budget one

Let d>1 be squarefree with mu(d)=+1; let r=min prime divisor of d, x=4^r>=64. Separate the factors j=1 and j=r from the normalized product. Their signs are +1 and -1, respectively. All remaining j are odd >=r+2, so their increments sum to at most S=1/(15x). Write

    R_d=(5/4)/(1+1/x) * E, 1-S<=E<=1/(1-S).

Since (1+1/x)(1-S)>1, R_d<5/4. Also R_d>1 by the previous envelope. If W_d=1, the only allowed numerator 2^(H_d-D_d)*5 with 1<=F_d<3/2 is 5/4. Hence

    (1+1/x)(1-S)<=F_d<=(1+1/x)/(1-S),
    1+9/(10x)<F_d<1+11/(10x).                         (1)

There is at most one mixed leaf with t=1, and no leaf with t>=2 (W_d=1 includes source valuation). By the factor of any one leaf and (1), a pure leaf must have h>=2r+1: otherwise h odd implies h<=2r-1 and p<=x/2-1. A mixed leaf must have h>=2r-2: otherwise h even implies h<=2r-4 and p<=5x/16-1. These smaller values contradict the upper bound in (1).

**Claim. Exactly one of the following two labels is a leaf of P_d:**

    A_r=2^(2r+1)-1=2x-1,
    B_r=5*2^(2r-2)-1=5x/4-1.

If neither is a leaf, pure leaf exponents are odd >=2r+3, giving sum 2/(p+1)<=1/(3x). The sole possible mixed leaf has even exponent >=2r, giving at most 2/(5x). Graham gives

    F_d<=1/(1-11/(15x))<1+9/(10x),

contradicting (1). If both are leaves, their two factors alone give F_d>1+1/(2x)+4/(5x)=1+13/(10x), also contradicting (1). This proves the claim. The strict rational comparisons hold for every x>=64 by clearing positive denominators. No assumption of actual primality of the candidate labels is made: their forced presence requires it.

For the same r at most two such W=1 packets can exist in a solution, because their disjoint supports must use distinct labels from {A_r,B_r}. The capacity is zero if both labels are composite, and at most one if one is composite. It can be lowered further if a label is already supplied outside the packets in this group. Example of a uniform zero-capacity class: r prime, r=4 mod15. Then r>=19, 2r+1 is a proper multiple of 3, so A_r is composite. Also r=4 mod5 and 4 has period 5 modulo 11, so 5*4^(r-1)=5*4^3=1 mod11; B_r>11 is composite. Thus no W=1 positive squarefree packet with this least prime is possible. This does not forbid r|s itself.

## 4. Global transfer-budget bound

Let k=omega(s), N=2^k. Order distinct prime factors r_1<...<r_k. For i<=k-1 there are 2^(k-i-1) nonempty even subsets with least index i (an odd number of later primes must be chosen); for i=k there are none. Let c_i be the count of prime labels among A_(r_i),B_(r_i), or any rigorously justified upper bound on that count (2 is always safe). Put

    C=sum_{i=1}^{k-1} min(2^(k-i-1),c_i).

Among the N squarefree packets, d=1 costs 1; at most one negative packet costs 0; no negative costs 1; all other negative packets cost >=2; at most C nonempty positive packets cost 1, and all the rest cost >=2. Consequently for k>=1

    sum_{squarefree d|s} W_d >= 2N-3-C.

For k>=2, C<=2(k-2)+1=2k-3, giving

    X>=2^(k+1)-2k.                                    (2)

This applies even when s is not squarefree, because the remaining costs are nonnegative. For k=0, X=1; for k=1, X>=1. The bound (2) improves the previous squarefree lower bound X>=2^k-1 by 2^k-2k+1, positive for k>=2.

We can combine this with the preceding packet-leaf theorem (local proof in packet_leaf_20261201.zip). For nonsquarefree d let c=d/rad(d)>1. A positive packet cannot be pure (its normalized ratio is between 1 and 4/3, so F_d>3/2 if W_d=0). A pure negative packet forces the leaf 2^(2c+1)-1, so at most one is pure for each c dividing s/rad(s), c>1. This prior theorem follows from the same normalized product bound at x=4^c: R_d in [(1-S')/(1+1/x), 1/((1+1/x)*(1-S'))] where S'=1/[x(x^2-1)], and pure negative F_d=1/R_d satisfies 1+1/(2x)<F_d<x/(x-1). All pure leaf exponents h>2c; absence of h=2c+1 gives Graham bound <=1/(1-1/(3x))<1+1/(2x). Thus there are at most tau(s/rad(s))-1 pure nonsquarefree packets, yielding for k>=2

    X>=tau(s)+2^k-tau(s/rad(s))-2-C
     >=tau(s)+2^k-tau(s/rad(s))-2k+1.                  (3)

All quantities here are finite integers. In particular e>=X>=2^(k+1)-2k. This is a lower bound on transfer cost, NOT an absolute bound on a or e. It does not exclude the k=1 prime-half family and does not settle the even-e branch. No prior 69 conditional branches are claimed closed.

## 5. Regression and formalization status

Run `python audit.py > result.json`. Only standard-library integer and Fraction operations are used. The direct normalized Möbius formula is checked for all odd squarefree d<=2001 (1 trivial, 411 negative, 400 positive nonempty). The positive checks concern the formal ratio at W=1, not actual compatible supports. 200 additional x=4^r envelope tests for odd r=3..401, explicit subset enumeration through k=16, 13,120 relaxed per-group allocation patterns, 79 primes r<5000 in the simultaneous-composite class (trial division), and two genuine ExactData controls (a,e)=(2,1),(6,1) were checked. The controls are outside H2's e>=41. Two executions generated identical JSON. No finite test substitutes for the proof above. `Erdos1052OneBudgetArithmetic.lean` gives elementary cleared rational-inequality candidates, uncompiled and not counted as kernel-verified. Lean/lake and pinned Mathlib were not available in this environment.

## 6. Sources and limits

Original parent: https://github.com/lefttosolve2/open-math-agents/pull/42923 (previously confirmed merged, fresh retrieval failed). Shared ledger: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-shared-ledger/diagnostics/ERDOS1052_SHARED_LEDGER.md (fresh retrieval failed). Previous verified two-source decomposition, pure packet notes and Graham identity are used; no claim of new literature priority. Compare especially research commit 4b8e0e9dedb6dad4d2d727b2a277b60ce9645a8b and the latest hand-research reduction before assigning new M/C IDs. Do not replace the original H2 or assume bounded X. No official submission, beat, note, lease change or new problem assignment.
