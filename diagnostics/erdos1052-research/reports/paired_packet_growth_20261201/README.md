# Erdős 1052 — paired cyclotomic packets and growing transfer budgets

2026-12-01 JST. Research only; original H2 is open. Status M (paper proof) and C (exact finite regressions). The original H2 target remains `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Starting shared-ledger blob `00f00853d74db21eb4651516bdc56d28fea8abb0`, sections 1–17. Checked phase9 verification.json blob `d7e84331fd984b7d8a7dbba8f046acd7cce6102a` (66 Lean files, 293 distinct audited declarations recorded by prior researchers). Fresh parent PR retrieval failed; R2 commit retrieval rate-limited; retain the precise previously confirmed target and §17 state (two unsolved reduction hypotheses; submitted branch not official checker-accepted). No official lease, beat, note, submission, or assignment change. New paper theorem is distinct from prior independent-packet fixed baseline certificate; related unindexed branch overlap cannot be ruled out. Prior unmerged ledger appends are preserved separately.

## 1. Exact two-source data

Assume positive a,e and a finite set P of distinct primes other than 2,5 with

    (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p.    (E)

Use the established complete unique-supplier ordinary-prime forest. For each factor in a cyclotomic factorization of either source, take the full forest of descendants of its ordinary prime factors. Ordinary prime valuations in (E) give disjoint forests for distinct factors (even across sources). In any such packet with source factor Q and support S, cancellation gives

    F(S)=prod_{p in S}(p+1)/p = 2^H 5^W / Q,
    H=v2(Q)+sum_S v2(p+1), W=v5(Q)+sum_S v5(p+1).

If a source has several packets, H and W are additive; source costs are included. In particular, for the binary source, total W=X; for the five source, total H=Y+1, where Y=sum_{D5}v2(p+1), because v2(5^e+1)=1. The known transfer equations yield X<=e, Y<=a, 2^Y<5^X<2^(Y+1), X>0. Also F(P)<2, all packet F>=1. When e is odd the established a=2s (s odd) holds, and 3 belongs to D5; thus F(D2)<3/2.

## 2. Pairing / grouping identity (both sources)

Let B>=2 be an integer, u odd positive, Q_d=Phi_(2d)(B) for d|u. Define R_d=Q_d/B^phi(d). For the binary source with a=2s use B=4,u=s (Q_d=Phi_(4d)(2)). For the five source with e=2^b v use B=5^(2^b),u=v (Q_d=Phi_(2^(b+1)d)(5)). This five-source use does not require b<=2, so it includes all original H2 branches with 8 not dividing e.

For any prime q and m>=1 with u=q^m u0, q not dividing u0, and d|u0, group all packets indexed by d q^j, j=0..m. Exactly

    prod_{j=0}^m Q_(d q^j)=Phi_(2d)(B^(q^m)),
    prod_{j=0}^m R_(d q^j)=Phi_(2d)(B^(q^m))/B^(q^m phi(d)).   (1)

Proof: the Mobius product for Phi_(2d)(B) is prod_{l|d}(B^l+1)^mu(d/l). For j>=1 the normalized factor for d q^j is the quotient of the normalized factor for d at bases B^(q^j) and B^(q^(j-1)); only the last two q-adic levels occur in the Mobius sum. Multiply and telescope. The degrees add by sum_{j=0}^m phi(q^j)=q^m. For m=1 and d squarefree this is the pairing identity. It can be used on just the squarefree divisors of u even if u is not squarefree; omitted packets have F>=1 and nonnegative costs.

For c=d/rad(d), x=B^(q^m c), epsilon=mu(rad(d)), the right normalized ratio R in (1) is prod_{l|rad(d)}(1+x^(-l))^mu(rad(d)/l). The l=1 factor is (1+1/x)^epsilon. The sum of the other increments is <=S=1/[x(x^2-1)] (all odd l>=3). From prod(1-z_i)>=1-sum z_i and 1/(1+z)>=1-z for z>=0,

    (1+1/x)^epsilon (1-S) <= R <= (1+1/x)^epsilon/(1-S).

Since S<1/x^2 for x>=2, and (1+1/x)(1-S)>1, these imply

    1-1/x < R < x/(x-1),  and sign(R-1)=epsilon.              (2)

This bound is uniform in the other divisor d, not a finite range of exponents.

## 3. Positive group costs and a universal cheap-group bound

Binary odd-e groups: cost C is the sum of W. A positive-sign packet (mu(rad(d))=+1) cannot have W=0. Indeed its R_d is strictly between 1 and 4/3 by (2) with x=4^c. If W=0 then F=2^(H-2phi(d))/R_d>=1 forces the numerator >=2, hence F>3/2, a contradiction. At least one of d,dq has positive sign. Thus every group in (1) has C>=1. Its product abundance is F=N/R with N=5^C 2^z, z integral, by the exact cancellation formula. All group abundances multiply to at most F(D2)<3/2.

Five-source groups: cost C is the sum of H. Each packet has H>=1: Q>1 is even, in which case its source v2>=1, or odd and has an ordinary prime divisor (Q is coprime to 5), whose p+1 is even. Thus C>=m+1, in particular >=2. Its product abundance is F=N/R with N=2^C 5^z, z integral. The total group abundance is <=F(D5)<2. This applies to odd and even e.

General arithmetic lemma. Let p,b be distinct primes, C>=1, N=p^C b^z, z integral. Suppose F=N/R>=1, R obeys (2), and 1<=C<=w. Write A=p^w. If x>=2(A+1), then

    F>1+1/(2A).                                              (3)

Proof: N cannot equal 1. If N<1, it is p^C/b^t for t>=1, with denominator >=p^C+1; hence N<=A/(A+1)<R, contradiction. If N>1, its denominator is 1 (z>=0) or b^t<p^C<=A; the numerator minus denominator is a positive integer, so N>=1+1/A. Thus F>(1+1/A)(1-1/x)>=1+1/(2A). The last inequality is precisely x>=2(A+1).

If all groups satisfy the same lower bound on x and their product is <T, each of t groups of cost at most w has (3), so 1+t/(2A)<=product<T by Bernoulli. In binary groups t<A=5^w. In five groups t<2A=2^(w+1). This result does not require bounds on leaves, branch counts, exceptional vertices, source sizes, or multiplier values. It does require the exact packet partition derived from (E).

## 4. Superlinear bounds in the number of squarefree packets

For binary odd-e let k=omega(s)>=2 and N=2^(k-1). Pair all squarefree divisors along the largest prime q|s. There are N pairs; q>=2k+1 since all k primes are odd and distinct. x>=4^q. Write W*=max{w:5^w<=N} (integer, w=0 allowed). For every 1<=w<=W*, 4^q>=2(5^w+1), so at most 5^w-1 pairs have cost <=w. The finite layer-cake identity sum C_i=sum_{w>=0} #{i:C_i>w} gives

    X >= N(W*+1) - (5^(W*+1)-5)/4 + W*.                       (4)

Therefore X >= N log_5 N - O(N) uniformly; in particular X/(2^k) tends to infinity as k tends to infinity, over all hypothetical odd-e solutions. This is stronger in order of growth than a fixed constant times 2^k. The previous fixed baseline and new estimates can be combined by taking their maximum. They are necessary lower bounds on X<=e, not upper bounds on a.

For the five-source let k5=omega(v)>=3, N5=2^(k5-1), pair squarefree divisors by the largest odd prime q|v. For w=2..k5-2, 5^q>=2(2^w+1), and at most 2^(w+1)-1 pairs have cost <=w. Every pair costs >=2. Sum the layers:

    Y+1 >= N5(k5-3)+k5+5.                                    (5)

For k5=3 the sum over w is empty and (5) is 2N5. For k5=2 use Y+1>=2N5. In particular Y+1 >= N5 log_2 N5 - O(N5). Since 5^3=125<128=2^7 and 2^Y<5^X, we have 3Y<7X, hence any lower bound Y+1>=B5 implies X>=floor(3(B5-1)/7)+1, and a>=B5-1. This includes the even-e branch, but does not give an absolute upper bound there.

More generally the same cheap-group and layer inequalities apply to all tau(u/q^m) groups in (1), with common x>=B^(q^m). No squarefree assumption is needed in that version. If the threshold fails for a particular layer, use zero contribution for that layer, not an unjustified extrapolation.

## 5. Prime-power s and large-core packets

This part uses the earlier pure-negative packet leaf theorem, with the following independent proof for the required scope. In the binary odd-e case a=2s, a packet with W=0 and negative sign satisfies F=1/R_d by (2) and F<3/2, hence 1+1/(2x)<F<x/(x-1), x=4^c. The lower bound follows from (1+1/x)(1-S)>1+1/(2x), since S=1/[x(x^2-1)] and x>=4. All leaves are Mersenne primes 2^h-1; 3 absent in binary forest, so h is odd prime >=3. Each leaf factor <=F forces h>2c. If h=2c+1 absent then all h>=2c+3 and sum over leaves 2/(p+1)<=1/(3x). Graham telescoping inequality gives F<=prod_leaves(1-2/(p+1))^(-1)<=1/(1-1/(3x))<1+1/(2x), contradiction. Thus leaf 2^(2c+1)-1 is forced. If c>1 and c=1 mod3, then 2c+1 is composite (>3); this leaf cannot be prime. Consequently such a packet cannot have W=0.

For s=q^m, q prime >3, choose d=q^(j+1) with 1<=j<=m-1 and q^j=1 mod3. All these costs are positive; their core c=q^j. If q=1 mod3 there are m-1 eligible indices, otherwise floor((m-1)/2). For each w>=1 let E_w be the number of these indices with 4^(q^j)>=2(5^w+1). At most 5^w-1 of that subset have cost<=w by (3). Charging d=1 separately (W=1) gives the unconditional necessary bound on the specified prime-power subclass:

    X >= 1 + E_0 + sum_{w>=1} max(0,E_w-(5^w-1)),             (6)

where E_0 is the full eligible count. For the sum only finitely many nonzero layers occur. Because q^j grows at least exponentially in j, and the threshold on c is O(w), the omitted early indices are O(log(w+1)). Summing through floor(log_5 E_0) yields X>=E_0 log_5 E_0 - O(E_0 + log E_0 log log(E_0+2)), uniformly over q>3. In particular the required budget per exponent m is unbounded as m tends to infinity (even for q=2 mod3). This improves the earlier linear asymptotic constraint, not the absolute H2 bound.

## 6. Exact-grid refinement (reproducible finite lower bounds)

For fixed w and minimum allowed cost Cmin, enumerate Cmin<=j<=w. Define U_w=min p^j/b^floor(log_b(p^j))>1 and V_w=max p^j/b^(floor(log_b(p^j))+1)<1. All logs are computed by integer power comparisons, not floats. If V_w<1-1/x, the N<1 case is impossible, so F>U_w(1-1/x). For f=U_w(1-1/x)>1, t<=ceil((T-1)/(f-1))-1. Otherwise make no cheap-group claim. The layer sum through any finite w is valid; no claim beyond the chosen cutoff. For high-core single packets choose a sufficient x=max(floor(1/(1-V_w))+1,ceil(2U_w/(U_w-1))) so F>1+(U_w-1)/2. Use the number of cores with 4^c>=x in the layer bound. This avoids evaluating enormous 4^c in the primary program. In all numeric tables use conservative q_min equal to the kth odd prime, not restrictions from additional sieves. No rounded real arithmetic or assumed primality of untested integers.

Executed result: 324 exact normalized product identities (including non-squarefree d and B=4,5,25,625), 1740 rational-gap regression cases, six source packet identities in three genuine controls (a,e)=(2,1),(6,1),(18,4), all outside e>=41. Two identical result.json runs. Independent normalization recurrence and arithmetic progression count agrees on 30 squarefree-pair tables and 12 prime-power examples. Commands `python audit.py > result.json` and `python independent.py result.json`. Numeric tables use max_w=1024. For k=8,9,10 the binary lower bounds are 10122,28810,86762 respectively (previous local fixed baseline 6995,14485,29527). For k5=10, five-source pair bound Y+1>=243650, implying X>=104422 by the rational transfer inequality. For q=7 or13, m=1000 the prime-power arithmetic bound is X>=153726; m=10000 gives X>=9345922. Examples may independently be excluded by earlier modular conditions; these are lower-bound calculations, not candidates or complete solutions.

The Lean file contains only uncompiled rational cross-multiplication candidates; local Lean/lake/pinned Mathlib unavailable. No new kernel-checked declaration, no new axiom report, no change to prior counts. The new theorem shows that any escaping sequence with many cyclotomic packets has growing transfer cost, including a superlinear bound for prime-power s; it does NOT exclude increasing X, fixed omega(s) with large prime factors, or general escaping L and K. Do not use (4) in even-e binary branch or infer a solution from passing tests. Next: connect the paired budget to the opposite source through order constraints or prove a uniform upper bound on X in a genuine balance. The original H2 remains open.
