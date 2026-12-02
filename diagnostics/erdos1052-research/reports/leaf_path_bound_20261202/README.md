# Erdős 1052 — path bound allowing arbitrary internal five-adic charges
2026-12-02 JST. M = paper proof; C = exact arithmetic checks; P = uncompiled Lean candidate; O = open. Original H2 and official assignment unchanged. Start index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc, ledger 712acf203d3d0911fb9752bed7880e770dab355e (both retrieved after an earlier 429). Direct git transport from this runtime failed DNS resolution. Earlier paired-packet, charge-orbit, and pure-tree local SHA256SUMS all verified; no old counts added. Earlier pure-forest path bound in reports/prime_power_budget_20261202/README.md (blob 337e14192100397bb40bacfb9515b8969cf0e82c), paired-packet refinement in reports/paired_packet_cap_20261202/README.md (blob e4a8698837577fd583c79a345f09f8a3db0100c8). The new result is an upper envelope for paths starting at pure leaves, even when all internal five-adic charges are unrestricted. H2 applications below may overlap earlier forced-prime results; no new disjoint solution-class counts or literature priority claimed.

## 1. Exact setting and path partition (M)
Ordinary primes exclude 2,5. Under the original positive exact balance (E), a usual prime p occurs once, with exactly one supplier among the two sources or p'+1. A finite complete child-closed forest thus has p+1=2^h 5^t prod(children q), h>=1,t>=0, with distinct ordinary children and unique parent. Every edge strictly decreases the label toward the child. A pure leaf is a leaf with t=0; a mixed leaf is a leaf with t>=1. **No condition t=0 on an internal vertex is imposed.** Define r(p)=(p+1)/p, kappa(p)=(p+1)/(p-1).

Choose exactly one child of every nonleaf. These chosen edges partition vertices into disjoint upward paths starting at the leaves. Every upward step from p to its parent q obeys q>=2p-1. Then r(q)<=p/(p-1)*(q-1)/q. Telescoping gives a whole path from p at most kappa(p), and a tail starting at a specified parent q at most kappa(q). In a 3-free complete forest every prime is 1 mod3: a 2 mod3 prime supplies 3. Thus h+t is odd at every vertex. A pure unary parent has multiplier 2^h (h odd); a mixed unary parent has multiplier 2^h5^t>=20, since h,t>=1 and h+t odd; a branching parent has multiplier relative to its selected child >=14. These are valid even if other paths begin with mixed leaves.

If p=3 mod5 in a 3-free forest, pure unary continuations must have h=3 mod4 (h=1 mod4 gives a multiple of 5), and retain residue 3 mod5. Such a parent is >=8p-1. Every other continuation has multiplier >=14. By backwards induction the product strictly above p along its path is at most A(p)=1+1/[7(p-1)]. For a pure unary step, r(q)A(q) is decreasing in q, and

    A(p)-r(8p-1)A(8p-1) = 3(9p-2)/[7(p-1)(4p-1)(8p-1)] > 0.

For the other continuations kappa(q)<=kappa(14p-1)<A(p). The empty tail is covered.

## 2. Uniform envelope for paths from pure leaves (M)
In the 3-free forest the pure leaves have the form 2^h-1 with odd h>=3, and distinct h. Consider the path from 7. If it does not extend to 13, its first parent is >=97 (pure unary 55 is composite, larger pure unary >=223, mixed unary >=139, branching >=97). If it includes 13 but not 103, the next parent is >=181 (25 composite, larger pure unary >=415, mixed unary >=259, branching >=181). If it includes 103, use A(103). Each path stopping before a listed step is included in the same upper bounds. Hence its full contribution is at most

    C7=max(r(7)*kappa(97), r(7)*r(13)*kappa(181), r(7)*r(13)*r(103)*A(103)) = 45760/36771.

For the path from 31: without 61 its next parent >=433 (247 composite); with 61 but not 487 next >=853 (121 composite); with 487 next >=3895 (973 composite, mixed unary and branching even larger). Thus

    C31=max(r(31)*kappa(433),r(31)*r(61)*kappa(853),r(31)*r(61)*r(487)*kappa(3895))=2048/1947.

The path from 127 contributes at most 64/63. Every other pure leaf has h>=13, because 511 and 2047 are composite. The sum of 2^(1-h) over odd h>=13 is 1/3072. For a finite collection, prod(1-x)>=1-sum x, so the product of all remaining pure-leaf path contributions <=3072/3071. Missing leaves only decrease the upper envelope. Consequently the product over the paths starting from **all pure leaves**, regardless of the number and charges of internal mixed vertices, is at most

    U = (45760/36771)*(2048/1947)*(64/63)*(3072/3071)
      = 558345748480/419737545297 < 4/3.

This is not a claim that the whole forest has ratio <=U if it also contains mixed leaves. The extension beyond the old pure-vertex theorem is that the paths from pure leaves may themselves include arbitrarily many mixed internal vertices, and other paths may have mixed leaves.

## 3. Mixed-leaf path bound and the role of 3 (M)
The smallest mixed leaf is 19, and every other mixed leaf is >=79: leaf labels 2^h5^t-1 with h,t>=1,h+t odd below79 leave only 19 and composite 49. For the 19 path in a 3-free forest: if no 37 then next >=151; if 37 but no73 then next >=517 (295 composite); if 73 reached then next >=1021 (145 and583 composite). The parity and multiplier bounds in section1 cover arbitrary internal charges and branching. Therefore

    C19=max(r(19)*kappa(151),r(19)*r(37)*kappa(517),r(19)*r(37)*r(73)*kappa(1021))=56/51.

For any other mixed leaf, kappa(p)<=kappa(79)<C19. In particular a single mixed-leaf path has this uniform bound. For arbitrary number of mixed leaves >B, their product of path bounds is <=1/(1-S_B), where

    S_B=sum_{h,t>=1,h+t odd,2^h5^t>B+1} 2/(2^h5^t).

This is a convergent geometric majorant including composite candidates. At B=100000 its exact value is 112247/1152000000. The two geometric summation orders in audit.py agree. No upper cutoff on actual primes or number of leaves.

If 3 occurs, remove its entire ancestor path to get a 3-free child-closed forest, without changing its other leaves. If 3 is parentless its contribution is 4/3. Otherwise its parent beta is the unique 2 mod3 ordinary prime, beta>=11; beta=17 impossible by 9|18. If beta>=23 then path product <=(4/3)*kappa(23)=16/11. If beta=11, the next parent q, if present, has multiplier 2^h5^t times other child product with h+t even (the child beta is 2 mod3 and all other children 1 mod3). Thus q=43 or q>=109. In the latter case contribution <=(16/11)*kappa(109). In the former case all further ancestor vertices and their children are 1 mod3, so A(43) applies. The uniform bound for the whole path from3 is therefore

    C3=max(4/3,16/11,(16/11)*kappa(109),(64/43)*A(43))=9440/6321.

This remains true with arbitrary internal charges. All leaves pure implies F(P)<=U*C3=89335319756800/44968830912243 < 2/[(1+2^-8)(1+5^-41)].

## 4. Direct caps on entire structural classes (M/C)
Write R(a,e)=2/[(1+2^-a)(1+5^-e)]. Exact balance F(P)=R(a,e) with e>=41. Monotonicity of R gives a<=7 whenever the all-pure-leaf assumption holds. This statement allows mixed internal vertices; it is not the squarefree odd-part theorem.

Stronger: assume at most one mixed leaf <=100000, with arbitrary many mixed leaves beyond that threshold. For odd e, 3 is a true five-source root and has no ordinary parent. Removing it gives a 3-free forest. Consequently F(P)<=(4/3)*U*C19/(1-S_B)<R(6,41), so a<=5. The cap applies without any assumption on X, individual h/t, depth or vertex count.

For e=4 mod8 and either a odd or 4|a, first remove the fixed complete source component 313->157->79 (factor 320/313). Its leaf79 is not counted in the extra mixed-leaf condition. If a odd, 3 is a true binary-source root. If 4|a, the original filters imply v2(a)>=20 and the binary source is 5-free and 2 mod3. Exactly one binary root beta=2 mod3 supplies3, with beta>=2^21+1 by ord_beta(2). Removing beta leaves 3 parentless, and loses a factor <=K=(2^21+2)/(2^21+1). No new leaf is created by removing a root. Hence if at most one mixed leaf <=100000 **other than79** exists, then

    F(P)<=K*(320/313)*(4/3)*U*C19/(1-S_B)<R(8,41).

Thus a<=7, covering all large a in the stated class. The high-dyadic case contradicts a>=2^20 immediately. Odd e and odd-a e=4 mod8 also cannot satisfy the original H2: a<=7 is excluded by original filters and simple source checks. For completeness a>0; among 1..7 the parent filters exclude3,4,5,7. For a=1 the source supplies3, so F(P)>=4/3>R(1,e). For a=2 or6 the exact binary source closure is empty or {13,7}, respectively; transfer X=1 and Y=a-sum_D2 h=2. If e odd, 3 consumes all Y=2 and 5^e+1=6, i.e. e=1. If e=2 mod4 or4 mod8, the fixed source component consumes Y>=4 or6 respectively. Thus no H2 with a<=7. These applications are **conditional structural exclusions**, not a proof that the low-mixed-leaf hypothesis holds generally, and may overlap previous forced-prime results. No claim of new disjoint branch counts. They do not depend on a bound on the total five transfer or on high leaves.

The small-exceptional-parent case cannot be closed merely by replacing the local forest by a pure-leaf upper envelope. An exact relaxed forest on {3,11,43,7,13,103,31,61,487,127,8191,79,157,313} has one mixed leaf79, all other leaves pure, unique ordinary child supply, and the fixed five component. Its exact F=1407374883553280/702295080003043>2. It does not satisfy the exact sources and balance, and is NOT a counterexample to H2. This is a limitation witness for this relaxation only.

## 5. Verification and status
`python audit.py > verification.json` executed twice with identical bytes. Standard library exact Fraction arithmetic; 10000 algebra identity/inequality regression inputs, two independent geometric summation formulas at 9 cutoffs (B repeated in primary and cross-check), exact divisor witnesses and small relaxed forest trial-division verification. The uniform results follow from sections1–4, not finite extrapolation. Lean/lake unavailable; `LeafPathArithmetic.lean` is an uncompiled arithmetic candidate only, new K=0, no axiom audit. Original H2 remains open; unrestricted mixed low leaves, arbitrary internal charges beyond the path envelopes, and other parity cases remain. In particular no uniform upper bound on a, X, e, or the charge defects has been derived for all solutions. No assignment/lease/beat/note or official submission change.
