# Erdős 1052 — effective five-adic gap bound for arbitrary complete five-source forests
2026-12-01 JST. Mathematical proof (M), executed exact arithmetic controls (C), uncompiled Lean arithmetic candidates (U). Target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

## 1. Hypotheses and exact transfer identity (reused/derived)
Let a,e be positive integers and P a finite set of distinct primes excluding 2 and 5. Assume exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P) p.

This follows from the unitary-divisor product formula for n=2^a 5^e prod P and sigma*(n)=2n. Each ordinary prime has exactly one supplier on the left; all successors strictly decrease, so there are disjoint complete source forests D2,D5. For a vertex p write p+1=2^h_p 5^t_p prod_(child q)q, with h_p>=1 and t_p>=0. Since v2(5^e+1)=1 and v5(5^e+1)=0, the five-source roots have product (5^e+1)/2. Set

    H=sum_(p in D5) h_p, W=sum_(p in D5) t_p,
    X=v5(2^a+1)+sum_(p in D2)t_p=e-W,
    J=# {p in D5:t_p>0}.

Define F_i=prod_(p in Di)(1+1/p). Cancellation of all ordinary factors within each complete forest and the exact balance give

    2^H = (5^e+1) F5/(2*5^W),
    (1+2^-a)(1+5^-e) F2 F5=2.

Consequently 5^X/2 < 2^H < 5^X. The lower bound follows from F5>=1 and the strict source factor; the upper follows since (1+2^-a)F2>1. The five source is nonempty, so H>=1 and X>=1. Thus H=floor(log2(5^X)), H<=a (total dyadic vertex budget is a), and X<=H. These identities are not counted as novel results.

## 2. Arbitrary-forest five-adic gap theorem (new paper argument)
For vertices indexed by i with nondecreasing t_i, define S_k=sum_(i<=k)t_i and B_k=prod_(i<=k)(2^h_i+1), with S_0=0,B_0=1. If T=t_(k+1), we claim

    5^T <= (2 B_k+1) 5^S_k, hence T <= S_k+floor(log_5(2 B_k+1)).

Proof: retain the multiplier 2^h_i 5^t_i of each of the first k vertices, and replace the multiplier of every later vertex by zero. Evaluate the same rooted forest recursively using the rule value=multiplier*product(child values)-1. A cut vertex has value -1. All new values are odd signed integers, hence nonzero (induction from the leaves). Each modified value is congruent to the original vertex modulo 5^T, by induction using multiplication and the fact that 5^T divides every cut multiplier. Write P_cut for the modified root product. Since T<=W<e, the exact source identity implies

    2 P_cut-1 == 2 prod_(roots)p-1 = 5^e == 0 (mod 5^T).

The integer 2 P_cut-1 is odd and cannot be zero. For each retained vertex, |value| <= (2^h_i+1)5^t_i product |child values| because the latter product is >=1. Each cut value has absolute value 1. Induction, using disjoint subtrees, therefore gives |P_cut|<=B_k 5^S_k. Hence 5^T <= |2P_cut-1| <= (2 B_k+1)5^S_k. This proves the claim for every k, including repeated valuations. No primality or leaf-count assumption beyond the exact forest derivation is used.

Set B_all=prod_(p in D5)(2^h_p+1), c=floor(log_5(2 B_all+1)). For every positive t in sorted order, t<=S+c, where S is the preceding sum. Starting from S=0, iterate S_new<=2S+c to obtain

    W<=c(2^J-1),
    e<=X+c(2^J-1).

Furthermore at least one t_i=0: if all are positive, the k=0 cut gives P_cut=(-1)^(#roots), and 2P_cut-1 is 1 or -3, not divisible by 5. Thus J<=|D5|-1<=H-1. Because 2^h+1<=3^h for h>=1, we have c<=c_H=floor(log_5(2*3^H+1))<=H; the last inequality follows from 2*3^H+1<5^(H+1) by induction. Therefore

    e <= X+c_H(2^(H-1)-1), H=floor(log2(5^X)),
    e <= H*2^(H-1) <= a*2^(a-1).

The latter follows from X,c_H<=H. In particular e < X log2(5) * 5^X/2. This gives an effective bound on e for bounded X, and a logarithmic lower bound on X as e grows (X>=log_5(e)-O(log log e)). It also gives 2^J>=1+(e-X)/c when c>0. This is a transfer estimate in the reverse direction from the desired absolute bound on a; it does NOT prove a bounded, and it does not bound X. It is unconditional under exact balance, without assumptions on L5, L2, K, compression, or parity. For e>=41, the coarse table gives X>=3; no claim that this minor exclusion is new.

## 3. Full one-leaf packet cost bound (new consequence of previous deterministic prefix)
For any positive B and odd prime q, put E=Bq, C=5^B+1, Q=(5^E+1)/C. For instance B=b q^(j-1) is a prime-power cyclotomic packet of e=b*u, b a power of 2, q^j|u. Assume its complete descendants form a single leaf; then Q is prime by unique supply. Its chain p_0=Q,...,p_r, p_(r+1)=1 has p_i+1=2^h_i 5^t_i p_(i+1). Let H be the total h in THIS packet, W total t. Let H_i,W_i prefix sums, M_i=2^H_i 5^W_i, S_i=sum_(j<i)M_j. As in the preceding work, M_i p_i=Q+S_i and S_i<M_i.

For every composition of H into positive h, define an ideal recurrence initialized R=1,H_i=0,W_i=0:

    t*=v5(R+C*2^H_i), R_new=(R+C*2^H_i)/5^t*,
    W_new=W_i+t*, H_new=H_i+h.

Let D_exact(C,H) be the maximum final ideal W over ALL compositions of H. It is a finite integer function independent of q, of the actual prime chain, and of e. Define

    D(C,H)=sum_(j=1)^(H-1) floor(log_5(2 C 2^j)).

Then D_exact<=D: initially t*=0 (1+C=2 mod5), and R<=C*2^H_i inductively since the updated numerator is <=2C*2^H_i and h>=1. All later H_i are distinct integers from 1 to H-1.

If E>D_exact(C,H), follow the actual h-composition in the ideal recurrence. Inductively W_i agrees and R=(1+CS_i)/5^W_i. At each step the identity

    C*2^H_i*(p_i+1)=5^(E-W_i)+R+C*2^H_i

shows that t_i=t*, because W_i+t*<=D_exact<E. This also holds at the last step into 1. Thus W<=D_exact if E>D_exact. If E<=D_exact we make no such claim about W. In either case,

    5^E+1 < C*2^H*5^D_exact.

Indeed if E>D_exact, terminal affine identity gives Q<2^H5^W; if E<=D_exact, C*2^H>=12 makes the strict bound immediate. Taking logs, using D_exact<=D, log5(C)<B+1 and log5(2)<1/2 gives

    B(q-H) < (H^2+7H-2)/4.

In particular if 4B>=H^2+7H-2, then q<=H. All exponent sizes are allowed in this statement; it is conditional on one leaf of the given packet. For B=b fixed, the inequality gives a square-root lower bound on H as q grows. Dyadic H of disjoint packets sum to at most the full five-source H5, so this gives additive transfer constraints even when many such packets coexist. It does not cover packets with more than one leaf.

## 4. Residual L5=2 application
Use the previously studied residual e=bq, q odd prime, b in {1,2,4}, with exactly two leaves and the packet Q=(5^(bq)+1)/(5^b+1) one-leaf. This section is restricted to these conditions, not relying on unverified exclusion of any other residual. The base source factor (5^b+1)/2 has fixed chain 3 (b=1), 13->7 (b=2), 313->157->79 (b=4); dyadic and five-adic totals respectively (H0,W0)=(2,0),(4,0),(6,1). These chains and their costs are checked by direct factorization. The packet H is H5-H0, with H5=floor(log2(5^X)); it must be positive. Global e=X+W0+W. The preceding lemma gives

    e <= X+W0+D_exact(5^b+1,H5-H0)
      <= X+W0+D(5^b+1,H5-H0).

If e>D_exact, this follows by W<=D_exact. If e<=D_exact it is automatic. This is a uniform quadratic bound in X for this residual (the coarse D is O(H^2) for fixed b), in contrast to the general exponential bound. Exhaustive compositions through H=18 yield e<=23 for b=1,X=9; e<=20 for b=2,X=9; e<=20 for b=4,X=9 and e<=24 for b=4,X=10. All smaller feasible X rows through 9 are <41, so e>=41 in this residual requires X>=10 (>=11 for b=4). No conclusion about X above the enumerated H range; the all-H formula itself is proved independently. Not a proof that L5=2 is impossible.

## 5. Reproduction and status
Run from this directory:

    python audit.py > result.json
    python verify.py result.json
    python chain.py > chain_result.json
    python verify_chain.py chain_result.json
    python packet_controls.py

The first audit uses exact signed-integer bottom-up evaluation on 6000 deterministic random forest controls (composites and 1 allowed for arithmetic tests); independent verifier uses recursive subtrees. 38981 cuts, 4612 conditional inequalities, 11 controls with v5(2*root_product-1)>W. Three actual unique-supply five-source forests in e=1..14 (e=1,2,4); not all are claimed to extend to a full solution. 20 integer bound rows. Chain verifier enumerates subsets of cut positions and uses full affine numerator rather than the normalized R recurrence: 786432 compositions, including the empty composition across three b. Packet controls: 4096 exact power inequalities, including 484 thresholds. Both generated JSON results reproduced byte-identically. Finite controls validate implementations, not substitute for the paper proof.

`Erdos1052FiveGap.lean` contains three elementary arithmetic candidates; forest-cut theorem is not formalized. Lean/lake and pinned Mathlib absent here, so no new Lean kernel or axiom audit, zero verified declaration increment. No official submission, assignment, lease, note, beat or PR action.

## 6. Cross-chat provenance / synchronization
At start shared-ledger Contents and commit endpoints HTTP429. Integrated commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 was successfully retrieved via commit endpoint; its metadata and diff audit confirm actual IsUnitaryPerfect normalization, complete two-source partition, 22 modules and 72 distinct declarations, only propext/Classical.choice/Quot.sound, L2>=3,L5>=2,L>=5, unproved general compression and absolute H2. The global Graham audit and exact controls appear in the diff; no replay of those Lean builds here. Parent PR #42923 returned internal failure; parent source Contents endpoint HTTP429, public raw and PR web endpoints DisabledError. Latest full ledger and precise upstream parent H2 type could not be freshly obtained. Available local prior reports including deterministic_five_prefix_20261201 and older pending notes were inspected. Novelty against the latest unavailable ledger is provisional. Section 2 is independent of the earlier one-leaf digit-language and of R2 bounded-leaves/exceptional-vertices hypotheses; Section 3 reuses the deterministic prefix recurrence but proves a full-cost inequality. Original H2 and both R2 children remain unproved. Next: exploit the reverse transfer bound to target bounded X or a contradiction when X grows; in particular a bound on X alone would not yet bound a. Investigate analogous signed cuts on the binary source after controlling long zero-five-cost segments; avoid duplicating the other chat's compression claims.
