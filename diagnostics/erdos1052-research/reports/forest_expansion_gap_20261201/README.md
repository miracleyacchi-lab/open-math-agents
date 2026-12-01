# Erdős 1052 — signed forest expansion and gaps in exponent supports

2026-12-01 JST. M = paper proof; C = exact finite regressions; P = uncompiled Lean arithmetic candidates; O = open. Original H2 unchanged and open. Starting shared ledger blob 53efd860eb2666ed1eddfd48eadcd3ab4c6f7c3b; index d40459d81b6a3cb3669151f00d97f374b2b3797e. Integrated exact target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40, merged parent PR #42923 retrieved. The ledger §19 records corrected R2 branch publication, not upstream acceptance. Existing 22/72 and 66/293 audited counts are inherited, not incremented. Compare preceding signed cut (local valuation ordering) and S-unit triangular intercept arguments: here we use sums of valuations over ancestor-closed subsets of a complete source forest.

## General gap theorem (M)

Take a finite rooted forest with integer multipliers M_p=b^(u_p)c^(v_p), b,c>=2, u_p,v_p>=0, f_p=M_p prod_children f_q-1, R=prod_roots f_p. Assume C>=2, m>=1 and b^m | C R-1. An ancestor-closed subset A contains all ancestors of each member. Put u(A)=sum_A u_p, v(A)=sum_A v_p. By recursion,

    R = sum_A sigma_A b^u(A) c^v(A).

There is one signed monomial for each ancestor-closed A, including the empty set. Each root can be excluded with contribution -1 (no descendants selected), or included with its multiplier times the independent expansions of its children. The sign is (-1)^k, k counting excluded roots and excluded children of selected vertices. Retain the monomials even if equal exponents cancel.

Let D={u(A)}, U=max D=sum_all u_p, B0=C sum_A c^v(A)+1, K=floor(log_b B0). For s in D, s<m, let t=min(m,next member of D after s), or m if no next member. Then Z=C sum_{u(A)<=s} sigma_A b^u(A)c^v(A)-1 is nonzero (it is -1 modulo C). Omitted terms are divisible by b^t, as is CR-1, so b^t | Z. Also |Z|<=b^s B0. Thus t-s<=K. Summing from 0 through the truncated support gives

    m <= K |D intersect [0,m)|.                    (G1)
    U<m implies U <= K(|D|-1).                      (G2)

C>=2 is essential; the whole binary source with no factor of 5 has C=1 and is NOT covered by this argument.

## Positive-valuation contraction (M)

Remove vertices u=0, linking each positive vertex to its nearest positive strict ancestor, or making it a root. Let J,lambda be the vertex and leaf counts of this forest, and I its ancestor-closed subset count. Intersection with the positive vertices sends an original ideal to an ideal of the contracted forest; every contracted ideal extends by taking its ancestors in the original forest. Thus D is exactly the weight-sum set of contracted ideals. I(tree)=1+prod_child I(child); multiply over roots for a forest. Therefore |D|<=I<=2^J. Contracted leaves have disjoint original descendant trees, hence lambda<=original leaf count L.

Choose one child per nonleaf in the contracted forest, making lambda disjoint directed paths ending at the leaves. Their vertex counts j_i sum to J; an ideal meets each path in an initial segment. Therefore

    I <= prod_i(j_i+1) <= (1+J/lambda)^lambda        (G3)

when lambda>=1. For J=0, I=1 and D={0}. If lambda<=L0, pad the list with zero-length paths to get I<=(1+J/L0)^L0. The product need not be attained by valid ideals.

## Actual exact two-source balance (M)

Use the verified disjoint complete source forests D2,D5 in

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p

for positive a,e and distinct ordinary primes P other than 2,5. Write h=v2(p+1)>=1,t=v5(p+1)>=0, X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h. Existing identities: 2^Y<5^X<2^(Y+1), sum_D5 t=e-X, sum_D2 h=a-Y.

Five source: root product R5=(5^e+1)/2. Set b=5,c=2,C=2,m=e,u=t,v=h, U=e-X<e. Sum_A 2^h(A)<=prod(1+2^h)<=3^Y. Write K5=floor(log5(2*3^Y+1))<=Y. Then (G2,G3) imply

    e <= X+K5(I5+-1) <= X+K5[(1+J/lambda)^lambda-1]. (F)

J,lambda count vertices and leaves after contracting the t=0 vertices of D5, I5+ counts its ideals. J=0 gives e=X. If original L5<=L0 fixed, J<=Y<3X gives e=O_L0(X^(L0+1)), hence X=Omega_L0(e^(1/(L0+1))) as e grows. The previous one-leaf quadratic estimate is not counted as new. No general L5 or X bound.

Binary source: w=v5(2^a+1)>0, C=5^w,b=2,c=5,m=a,u=h,v=t. Root equation C R2-1=2^a, U=a-Y<a. Let I2 count full D2 ideals, N=|D2|. B0<=5^X(I2+1), since sum_A 5^t(A)<=I2 5^(X-w). Then

    a <= Y+[3X+floor(log2(I2+1))]*(I2-1).              (B)

If X,L2<= respective fixed bounds X0,L0 (L0>=1), I2<=(1+N/L0)^L0 and N<=a, so a=O_X0,L0((N+1)^L0 log(N+2)), N=Omega_X0,L0((a/log a)^(1/L0)) along a->infty. Empty forest gives a=Y. This is a stronger growth restriction in this scope, not a replacement of the earlier N-only Matveev bound. The w>0 hypothesis includes odd e via the parity theorem; do not apply (B) to w=0.

## Odd-quotient packets (M)

For b=2 or 5, B>=1, odd q>=3 (not necessarily prime), E=Bq, suppose b^E+1 divides the corresponding actual source. Q=(b^E+1)/(b^B+1) is odd >1, and its complete ordinary-prime forest is disjoint from the complementary factors by uniqueness. Write H=sum h, W=v5(Q)+sum t, N=count, I=ideal count.

Binary: C=(2^B+1)5^v5(Q)>=3, root equation CR-1=2^E. Use (G1) and B0<=2^(B+1+3W)(I+1), without any assumption U<E, to get

    Bq <= [B+1+3W+floor(log2(I+1))] I.                 (BQ)

For a=Bq with B,X,L2 fixed this proves the same polynomial-order lower bound on N for the quotient forest even when w=0. Taking B=2^v2(a) requires odd part q>1, and does not cover the pure power-of-two branch or make B uniform.

Five source: Q=R, C=5^B+1, H>=1. B0<=(5^B+1)3^H+1<5^(B+H) (at H=1: 3*5^B+4<5*5^B, then induction). Thus

    Bq <= (B+H-1) I+,                                  (FQ)

where I+ counts the contracted positive-t ideals. This generalizes the quotient result to arbitrary leaves and does not assume W<E. For B>=q, L<=L0, H>=L0*((q/2)^(1/L0)-1): if H<=B then q<2I+<=2(1+H/L0)^L0; if H>B>=q, Bernoulli gives the same bound. For q prime with q^m dividing oddpart(e), apply this to the pairwise disjoint quotient packets B=b0*q^(j-1) for j=2,...,m, b0=2^v2(e). If L5<=L0, then Y >= (m-1)*L0*((q/2)^(1/L0)-1). This constrains the opposite transfer but does not exclude growing Y.

## Exact verification (C), formal status (P), limitations (O)

Run python audit.py > verification.json. Actual local run twice, output byte-identical. Ancestor-closed subset enumeration and explicit signs compared to independent sparse polynomial recursion and direct integer evaluation. Positive projections compared to compressed ideal-count recurrence. 3,000 synthetic forest/base tests, 112,678 expanded ideals, 2,875 additional forced-precision cases (modular inverse), 18,478 gap checks, 2,121 trials with I<2^J. Three actual balance controls (a,e)=(2,1),(6,1),(18,4), six source tests, all outside H2; 42 small odd quotients trial-factored, 12 with unique ordinary supply (source-only, not necessarily global balances). Synthetic labels may be composite or 1. Finite tests do not substitute for the paper theorem.

Local verified ZIP erdos1052_forest_expansion_gap_20261201.zip contains README.md, audit.py, verification.json, Erdos1052ForestExpansionGap.lean, SHA256SUMS, LEDGER_PENDING.md. Local SHA256: audit.py 09e73229e3cc3426039b6c734bd63358610d6d982e38eacbc52d08af1f49859e; verification.json 7854f12cbfc5f9ef91a3360d70067078ed1ed18922608abc6c067a8b9ee16a38; Lean ce04c19d957e7f40cbb3009329726955f9365c3db157d7ea521f3602dc8f6070. The published README is an equivalent condensed version, not claimed byte-identical to the local README.

Lean/lake absent (command -v returned no path). Two elementary arithmetic candidates partial_nonzero/gap_power_le are uncompiled; no kernel acceptance or axiom audit, no increment to prior 293 declarations. No official submission, lease, beat, note, or target change. Original H2, R2 children, general L2/L5 and X bounds remain O. Next seek bounds on the attainable support D rather than on the count of all ideals using the exact cyclotomic supply. No claim of historical novelty beyond the consulted records.
