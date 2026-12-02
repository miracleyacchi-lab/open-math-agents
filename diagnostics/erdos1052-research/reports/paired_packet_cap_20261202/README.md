# Erdős 1052 — paired cyclotomic packets and bounded multiplicative defects
2026-12-02 JST. M = paper proof, C = executed exact checks, O = open. Original H2 unchanged. Start index 9f2b67a992aa5ffe9f874c499fa78db58c0702fc, ledger 712acf203d3d0911fb9752bed7880e770dab355e. Integrated exact target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and prior verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b at commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 retrieved. Prior packet-charge-orbit report, commit 83c31f298df6f870e7032f4964f67ff7305e09c6, now retrieved at blob 31c386109bce1b884c1abbe24bf8f8895a1ff82c. All 12 SHA256SUMS entries and ZIP SHA256 08e6a2d5b88d44accbd7b6873b66772ac266d940aa05c5b8989c1b94b68ae3d0 matched. Prior pure-tree archive's seven SHA256SUMS entries also matched. These prior checks and mathematical results are not new discoveries. New approach is pairing distinct packets and controlling multiplicative defects rather than merely bounding the number of distinct charges or enlarging an h cutoff.

## 1. Exact framework
Let the positive exact balance be

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p,

where ordinary primes P exclude 2,5 and occur with multiplicity one. Use existing unique-supply and complete-source forest results. Write e=b*u, b in {1,2,4}, u odd. For each d|u, Q_d=Phi_(2bd)(5); product Q_d=5^e+1. Nonbase packets d>1 are odd, 5-free, nontrivial, and squarefree in exact balance; their complete forests are disjoint. For each forest define H_d=sum v2(p+1), T_d=sum v5(p+1), and F_d=prod(1+1/p)=2^H_d*5^T_d/Q_d. H_d>=1 and 1<F_d<2. Base forest is 3, 13->7, or 313->157->79, respectively with F0=4/3,16/13,320/313. Define delta_d=log2 F_d. All delta_d>0, and sum_(d>1) delta_d<log2(2/F0)<1. This uses exact balance, not independent approximate ratio conditions. With alpha=log2(5) and g(f)=log2(1+5^(-bf)), the Möbius identity gives

    log2 Q_d=b*phi(d)*alpha + sum_(f|d) mu(d/f)g(f).

The identity applies also to d=1, but the nonbase forest formula is used only for d>1.

## 2. Paired-packet prime-count bound (M)
Fix an odd prime q|u, b and an integer C>=0. Put

    A=(5^b+1)^q/(5^(bq)+1), K=log2 A.

By binomial expansion A>1. Also A<(6/5)^q<2^(q-1) for q>=3. Its rational valuations are v5(A)=0 and v2(A)=q-1. For any integer c, A/5^c cannot be a power of 2: v5 would force c=0, v2 would force A=2^(q-1), contradicting the strict upper bound. Thus the minimum distance of K-c*alpha to an integer for |c|<=C is strictly positive. Let gamma>0 be any rational lower bound for that minimum. To construct it, for each c normalize A/5^c by a power of two to v in (1,2); take the minimum of (v-1)/v and (2-v)/2 over c, or a smaller positive dyadic rational. These bound log2 v and log2(2/v) below by integration and ln 2<1. The symmetry c<->-c yields the same lower bound for -K-c*alpha. This argument supplies exact computable gamma without numerical logarithms.

Choose integer R>=2 with

    2q*5^(-bR)/(1-5^(-b)) <= gamma/2.

Take a nonempty squarefree d|u with q not dividing d and all its prime factors >=R. The paired logarithmic identity is

    L_d=log2 Q_(qd)-(q-1)log2 Q_d
       = sum_(f|d) mu(d/f)[g(qf)-q*g(f)].

Because mu(d)=+/-1, the f=1 term is -mu(d)*K. Every other f>=R, and |g(qf)-q*g(f)|<=q*g(f)<2q*5^(-bf). The sum of their absolute magnitudes is <=gamma/2 by the geometric majorant over all f>=R. Hence if |T_(qd)-(q-1)T_d|<=C, the distance of L_d-alpha*(T_(qd)-(q-1)T_d) to Z is >=gamma/2. The exact packet equations give

    delta_(qd)-(q-1)delta_d = H_(qd)-(q-1)H_d + alpha*(T_(qd)-(q-1)T_d)-L_d.

Thus (q-1)delta_d+delta_(qd)>=gamma/2, and since both deltas are positive,

    delta_d+delta_(qd)>=gamma/[2(q-1)].

If k is the number of distinct other primes >=R dividing u, their nonempty subsets give 2^k-1 disjoint pairs of packets. Distinct d cannot collide with qd' since q not dividing d. Suppose at most M such pairs violate the charge-difference bound. The good pairs consume total log ratio at least (2^k-1-M)*gamma/[2(q-1)]; when this is nonpositive it gives no constraint. Since the total is strictly <1, always

    k <= floor(log2(1+M+floor(2(q-1)/gamma))).

The number of other odd primes <R is finite, so this bounds omega(u) uniformly in terms of b,q,C,M, with no magnitude cap on any of the other primes. In particular a bound on the total number of nonpure packets permits C=0, M equal to that bound. This still permits one or several arbitrarily large primes; it is not a bound on u itself.

**Near-saturation corollary.** Suppose a uniform product bound U on all nonbase packet ratios is known (e.g. U=2/F0). If the actual q-packet satisfies log2(U/F_q)<gamma/[2(q-1)], then no other prime r>=R can divide u with a good pair (d=r). If *all* such pairs are good, the largest prime of u is <=max(q,R-1); this is a bound derived from the budget, rather than assumed. Bad pairs may contain arbitrarily large primes, so cannot omit the all-good assumption in this corollary.

## 3. Multiplicative-defect exponent bound (M)
Fix b,q and write m=v_q(u). For j=1,...,m let

    D_j=b(q-1)q^(j-1), Q_j=(5^(b*q^j)+1)/(5^(b*q^(j-1))+1),
    x_j=g(q^(j-1)), eta_j=H_(q^j)+alpha*(T_(q^j)-D_j).

Then delta_(q^j)=eta_j+x_j-x_(j+1). Since x_j decreases to 0, sum_j |eta_j| <= sum_j delta_(q^j)+x_1-x_(m+1) < log2(2/F0)+log2(1+5^(-b))<1. The last exact product inequalities are 9/5,169/100,97969/50000<2 for b=1,2,4.

Since 1<F_(q^j)<2, H_(q^j)>=1, and Q_j<5^D_j, T_(q^j)<D_j. Thus Z_j=D_j-T_(q^j) is in [1,D_j], 2^H_(q^j)<2*5^Z_j, and eta_j=log2(2^H_(q^j)/5^Z_j) is nonzero. The rational gap yields |eta_j|>=1/(2*5^D_j): for any x>0, |log2 x|>=|x-1|/max(1,x), by integration and ln 2<1. The distinct numerator and denominator in the ratio are integers each <=2*5^D_j.

For a successive transition define c_j=T_(q^(j+1))-q*T_(q^j) and z_j=H_(q^(j+1))-q*H_(q^j). Then eta_(j+1)-q eta_j=z_j+alpha*c_j. Suppose |c_j|<=C except at most M transitions. If the defect is nonzero outside exceptions, its magnitude is >=1/(2*5^C): reduce to |log2(2^z/5^c)|, with 0<=c<=C by changing sign; if its magnitude >=1 the bound holds, otherwise 2^z is a positive integer <2*5^c (the c=0 case is immediate), and use the rational gap. The sum of magnitudes of all transition defects is <q+1 since sum |eta_j|<1. Hence the number of nonzero transitions is at most J=M+2(q+1)5^C (safe integer bound). On a run of L consecutive zero transitions starting at j, |eta_(j+L)|=q^L|eta_j|<1. Consequently q^L<2*5^D_j<2^(1+3D_j), so L<1+3D_j. Define increasing f(j)=j+3b(q-1)q^(j-1)+2. Splitting into at most J+1 zero-transition runs separated by nonzero transitions shows

    v_q(u) <= f^(J+1)(1).

This is computable, although enormous. It is distinct from bounding the number of distinct charge values: for example a charge sequence T_(q^j)=q^(j-1)T_q satisfies c_j=0 while having arbitrarily many distinct values if T_q>0. The proof still uses fixed q and the bounded-defect/exceptions hypotheses, not an unconditional multiplicity bound. If near saturation in section 2 bounds the whole prime support and these multiplicative-defect conditions are supplied on every remaining prime-power chain, the finite product of their bounded powers gives a computable upper bound E on e. Together with the existing divisor-chain cap (a=2s, s odd, Omega(s)>=R2(X)) this then implies a<=2(6E+1)^E because X<=e, Y<3X and R2(X)<=X. Neither the near-saturation nor the charge-defect conditions have been established for all H2 solutions, and a with other structure is not bounded by this argument.

## 4. Pure 653-anchor class: effective e cap and full exclusion (M/C)
Assume e=4u and 3 absent from D5, with D5 outside 313->157->79 pure (all t=0, equivalently X=e-1). This includes the high-dyadic 4|a branch under the extra purity hypothesis. The prior pure-forest bound is U0=767725404160/576249850323, from the proved path envelopes in prime_power_budget_20261202 (see links below). Assume 653|u. No other prime-size cutoff or h cutoff is assumed. The exact checks give gamma=1/4, R=2, C=0. Q_653=(5^2612+1)/626 has bit length 6056; Q_653 is odd and >1, so purity and 1<F_653<2 force F_653=2^6056/Q_653. The rational comparison yields

    log2(U0/F_653) <= 2(U0/F_653-1) < 1/10000 < 1/5216 = gamma/[2*(653-1)].

All d=r pairs are good because every nonbase packet is pure. The near-saturation corollary therefore excludes every other odd prime r, even arbitrarily large ones. Q_(653^2)=(5^(4*653^2)+1)/(5^2612+1) has bit length 3954300; 2^3954300/Q_(653^2)>U0. Hence v_653(u)=1 and e=2612 is the only possible exponent under the old bound.

A small *upper* envelope improvement excludes even that remaining class (and independently excludes 653|u without the pairing theorem). In the previous 3-free pure path estimate, the cap of the path from leaf31 was max(28/27,224/213,256/243)=256/243. Preserve the first two cases (without 61, or with 61 but without 487). For the path containing 31->61->487, the next parent is >=3895: 2*487-1=973=7*139 is composite, all h are odd so other unary parents have multiplier >=8, and branching implies multiplier >=14. The telescoping bound for the entire remaining path is <=3896/3894. The product for 31,61,487 is 512/487. Therefore the revised path31 upper bound is

    max(28/27,224/213,(512/487)*(3896/3894))=2048/1947.

Keeping all other factors of U0 unchanged gives

    U1=(45760/36771)*(2048/1947)*(64/63)*(3072/3071)
      =558345748480/419737545297.

The old path decomposition argument allows shared candidates as an overestimate; all other leaf bounds were already proved for arbitrary branching, no h/depth cap. The exact check yields F_653>U1, contradicting the improved pure-forest upper bound. Thus the entire stated extra class 653|u is excluded. This is one exclusion, not two; the earlier e cap illustrates the pairing theorem but the refined upper envelope independently suffices here. This example is not a general upper bound on e or a.

## 5. Verification and limits
Executed `python audit.py > verification.json`, `python verify.py > independent.json`, and repeated both; the second JSON outputs matched byte-for-byte. 192 exact cap rows with independent verification, 150 exact cyclotomic identity controls, 39,648 rational defect-gap controls, 434 zero-run controls, 1,500 independent synthetic recurrence controls. The anchor comparisons are exact integer/rational arithmetic, with an independent cross-multiplication verifier; no factorization of the enormous cyclotomic quotient is asserted. Regression tests are not proofs of universal statements; the paper proofs are sections 2–4. No Lean kernel run, no new Lean declarations accepted, no axiom audit. Full H2 remains open. In particular C,M, q and the largest prime are not bounded for all solutions; unbounded charge differences, unbounded smallest prime of u, and fixed-e binary multi-path divergence remain. No claim of solution percentage improvement, no official submission or lease change. Next target: prove the needed charge-difference control directly from disjoint complete source equations, or exclude the complementary unbounded-defect regimes; do not just increase the numerical cutoffs.

References (prior workspace results, not claims of new literature theorems):
- Exact H2 and integrated verification: https://github.com/miracleyacchi-lab/open-math-agents/tree/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130
- Prior charge orbit report: https://github.com/miracleyacchi-lab/open-math-agents/blob/83c31f298df6f870e7032f4964f67ff7305e09c6/diagnostics/erdos1052-research/reports/packet_charge_orbit_20261202/README.md
- Prior pure forest U0 proof: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-shared-ledger/diagnostics/erdos1052-research/reports/prime_power_budget_20261202/README.md (retrieved blob 337e14192100397bb40bacfb9515b8969cf0e82c)
- Prior divisor-chain report: https://github.com/miracleyacchi-lab/open-math-agents/blob/fc2ebaf9d3cedcfd7bcc3ea98fce694d4a207508/diagnostics/erdos1052-research/reports/divisor_chain_cap_20261202/README.md
