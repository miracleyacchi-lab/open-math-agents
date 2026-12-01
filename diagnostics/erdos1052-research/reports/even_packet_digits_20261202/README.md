# Erdős 1052: even-e cyclotomic packet valuation cost (2026-12-02)

M=paper proof, C=executed exact arithmetic, P=uncompiled candidate, O=open. Original H2 unchanged. Start index blob f2984440e677a63b4fa861a7659303bedc4fc32c, ledger 4ed99d236990bbe6e13347c9a63492de610e17bd; integrated 2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623, verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b retrieved. Parent #42923 merged, #169273 open/unmerged, head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95. K11 (root/leaf lower bound tau(u)), K25, previous discrete-prefix, rational-ray, and anchored-valuation reports consulted; no old counts added.

## M: every nonbase packet costs H >= 5

Assume positive exact balance (E) and complete disjoint ordinary-prime forests D2,D5 with unique supply. Ordinary primes are neither 2 nor 5. Each vertex p+1=2^h 5^t product(children), h>=1,t>=0. Let X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h=floor(log2(5^X))<=a. Write even e=b*u, b=2^v2(e)>=2, u odd. Q_d=Phi_(2bd)(5), d|u. For d>1 the packets are odd, squarefree, 5-free, >1 and pairwise coprime. Their descendant forests are disjoint. A root prime p of Q_d has ord_p(5)=2bd: any smaller order would have the same 2-part and a proper odd divisor f|d, forcing p into 5^(bf)+1 and another packet, contradicting unique supply. Thus root h=1.

For c=d/rad(d), k=bc even >=2, eps=mu(rad(d)) in {-1,1}, the Mobius product Q_d=prod_(f|d)(1+5^(bf))^mu(d/f) has least nonzero index f=c and all others >=3c. Therefore

    Q_d == 1+eps*5^k (mod 5^(k+2)), v5(Q_d-1)=k.     (D)

Every h=1 leaf is L(t)=2*5^t-1, t even >=4 (1,9,49 and all positive odd t excluded). An h=2 leaf is 3 or 4*5^s-1 with s positive odd. Positive-t leaves are -1 mod5. Labels distinct. Write H for sum of h in the packet. Suppose H<=4. Then there are at most four vertices. Below all comparisons are of the first two nonzero-position digits required by (D). First coefficients +/-2 or +/-8 fail modulo5; normalized coefficients 4,6,-4,-6,16,-44 fail modulo25. A coefficient -4 would need a next coefficient +1 modulo5 at the next exponent.

1. One root leaf is -1 mod5. Two singleton roots have distinct even t, first coefficient of Q-1 is -2. One root over a child must have root t=0; child h<=3. Positive child t gives Q=2 mod5, zero child t gives child 1,3,7 and root 1,5,13, none admissible and 1 mod5.

2. Three vertices, H<=4: three roots all leaves give Q=-1 mod5. Two roots give Q=(2*5^v*C-1)L(w), C a child leaf of h=1 or2. Q=1 mod5 forces v>0 (v=0 either root5 or Q=3 mod5). Q-1=4C*5^(v+w)-2C*5^v-2*5^w. For v<w, C=-1 mod5 gives +2, C=3 gives -6 modulo25 since k=v even and w>=v+2. For w<v coefficient -2. For v=w, C=3 gives -8; otherwise C=A*5^s-1, A=2 or4 and s respectively even or odd. Then Q-1=4A*5^(2v+s)-4*5^(2v)-2A*5^(v+s). s=v impossible (duplicate leaf or parity); s<v gives -2A (A=2 has even gap>=2); v<s gives -4 or -44 if A=4,s=v+1. All fail.
For one root t=0, chain requires its child 1 mod5 and t=0. Grandchild must be 1 mod5 if child h=1, or 3 mod5 if child h=2; available leaves respectively h=1 or2, or h=1, cannot meet this. Fork requires both leaves -1 mod5. Q-1=4B*5^(t+s)-4*5^t-2B*5^s, B=2 or4. B=2 has distinct even exponents, coefficient -4 and gap>=2. B=4 has opposite parity, s<t gives -8; t<s gives -4 or -44. Impossible.

3. Four vertices: all h=1. Four roots give first coefficient -2 (distinct even leaf exponents). Three roots: internal root over a leaf is -1 or 2 mod5, times two singleton leaves cannot give 1. Two roots have three shapes:
- Two size-two chains, Q=(2*5^v*C-1)(2*5^w*D-1), C,D leaves. Q=1 mod5 forces v,w>0. Unequal exponents give +2; equal gives +4 modulo25 at even k=v>=2.
- Fork plus singleton, Q=(2*5^v*C*D-1)L(w). v>0; unequal v,w give -2; equal gives -4 modulo25, since C*D=1 mod5^4.
- Three-vertex chain plus singleton, Q=(2*5^v*B-1)L(w), B=2*5^j*C-1, C=L(s), w,s distinct even >=4. v>0. j=0 gives B=4*5^s-3. For v<w coefficient 6 modulo25 (k=v even); for v>w -2; for v=w coefficient 4 modulo25. j>0, v!=w gives +/-2. If v=w and z=5^v, Q-1=4z(Bz-5^j C). v<j gives k=2v, coefficient -4 or 16 (j=v+1); j<v gives k=v+j even, j even, coefficient 4 modulo25. v=j gives 16*5^(3v+s)-8*5^(3v)-8*5^(2v+s), s!=v, coefficient -8.
One root has t=0 and four shapes:
- Four-vertex chain forces successive internal children 1 mod5 and t=0, but bottom parent of leaf is 2 mod5.
- Root over fork: fork vertex t=0, Q-1=16*5^(s+t)-8*(5^s+5^t), coefficient -8.
- Root with three leaves is 2 mod5.
- Root with leaf L(w) and B=2*5^v*C-1, C=L(s), requires v>0. Q-1=8C*5^(v+w)-4C*5^v-4*5^w. v<w gives k=v even, coefficient 4 modulo25; w<v gives -4 or 16 (v=w+1). v=w, z=5^v, Q-1=8z(zC-5^s), first coefficient -8 as s!=v (duplicate leaf otherwise).
This exhausts all shapes for H<=4. Hence **H_d>=5 for every d>1, for all even e under (E)**, with no exponent cutoff. For b=2,4 the known base forests have h0=4,6 respectively, yielding

    Y >= h0+5*(tau(u)-1),
    tau(u) <= 1+floor((Y-h0)/5),
    Omega(u) <= floor((Y-h0)/5).

This strengthens the valuation budget, not an absolute upper bound. Also the minimum root t is zero for odd root count and <=k otherwise, by Q=(-1)^r mod5^min_t. In H2 squarefree d has k=b<=4, so a minimal-t root is internal: t=0,1,2,3 give 1,9,49,249, t=4 gives 1249 with ord_1249(5)=624, wrong 2-part for b=2,4. More generally if 5|d or ord_d(5)>k (when coprime), a root leaf with t<=k cannot meet d|p-1.

## M: terminal inversion

For prime B, A divisible by B, J>1 and J,m_i B-units, p_i=m_i B^t_i-1>1 B-free, equation J prod p_i=A B^sum(t_i)+1 forces min t<=v_B(J*(-1)^r-1); equality if unique minimum by expanding the first nonconstant term. Recursively substitute minimum root(s), updating J by their product and A by B^sum selected t. For fixed child partition, all distinct t give at most r! candidate tuples without exponent scanning. Equal minima are handled by enumerating the nonempty tied subset and finite t range. For two roots, D=J*m1*m2-A>0, v=v_B(J-1). If t1<t2, t1=v and (D B^v-J*m2) B^t2=J*m1 B^v-J+1; symmetric other case. Equal exponents solve D z^2-J(m1+m2)z+J-1=0. At most four algebraic tuples; integrated with the prior terminal-chain equation in H=2 prefix search. General r-root inversion not integrated for H>2.

## C: executed results and reproduction

New X=20,b=2 (v2(e)=1) full exclusion: reference prefix 6261 nodes, 41700 screened labels, 35440 composite witnesses, 936 terminal, max cap 8269187261, no open branches. Independent Fraction/iterative subset/direct modular power/binary exponent search reproduced every count and max. Improved terminal solver: 4949 nodes, 31693 labels, 26745 composite witnesses, 951 pair-tail states, 352572 assignments. X20,b=1 and b=4 OPEN at 35001 nodes each; no all-X20 exclusion. Prior X18,b=4 regression closed, not a new exclusion. Previous global X>=20 unchanged.

Low-H controls H=1..4,t=0..16 cover 2069546 vectors, zero relaxed two-digit survivors. H5 finite exploratory survivors exist, no H>=6 claim. 1002 exact cyclotomic/modular controls, 764 order cases, 7 small factorizations. Terminal 9129 controls (6329 planted), 857125 independent bounded vectors, 2801 sibling comparisons, 6622 general solutions, 4612 distinct. All main tests rerun byte-identically, ALL_EVEN_FIVE_PACKET_AND_TERMINAL_CERTIFICATES_REPRODUCED. Finite controls are not the universal proof.

Run python reproduce.py > public_verification.json for independent low-H and X20,b2 checks, using Python standard library. Local original README SHA256 bd80dbe6004fb9a0c678776c00d510dbe2dafe45617079752287df53d678d94a, reproduce.py e5442e7024b96f1a3810429138117ccb1dca3159e51263701b70373e294c6810, public_verification.json 80b5109b699c7548809e02d7a4acff57d8805888e1c001a8cd68c25bddd48604. Full local archive includes README, source, independent verifier, exact logs, RUN.sh, SHA256SUMS, pending differences. Local archive vs individual public files are distinct. Lean/lake absent, three arithmetic candidates uncompiled/no axiom audit, no new K. Original H2 and R2 children open. Next H5 residual and aggregate packet cost vs transfer. No official note/beat/lease/submission/assignment changes.
