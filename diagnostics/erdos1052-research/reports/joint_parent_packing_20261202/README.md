# Erdős 1052 — simultaneous parent packing and a finite exceptional-root bound

2026-12-02 JST. M = mathematical proof; C = exact computation; P = uncompiled Lean candidate; O = open. Original H2 remains open. This is a direct all-size branch exclusion, not an increased lower bound on a, and not a claim of historical priority.

## Inputs and scope

Start research index blob `3c724bba7eb2e0262dd8044ce8b2b9676664c503`, shared ledger blob `14e7d829c00cbb7eaf5b1ec7ab0b99a2036772b1`. Pinned parent H2 blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8` at upstream `a281424dd2b3c2298ce896065a48a01f50f853e5`. Prior high-dyadic prefix report blob `de57181c5be94db354286d6d7e936d3fb4fc1d8e`, complete source bundle commit `d6763ef3f64387304d770ce504c3e453d4ebc7b0`. The preceding local root-core packet cap report was inspected for overlap, but its publication status was not checked and no results from it are counted here. Previous exact forest/unique supply and high-dyadic results are inputs, not new K declarations.

Assume the exact original H2 balance in the branch 4|a, e=4 mod 8, with a=v2(n), e=v5(n)>=41. The parent dyadic exclusions imply k=v2(a) is 20, 24, or >=33. Each ordinary binary source root has v2(ord_p(2))=k+1 and p>=2^21+1. Here ordinary means an odd prime other than 5. The binary source 2^a+1 is 5-free and is 2 mod 3, so a unique exceptional root beta=2 mod 3 occurs; its successor supplies 3. All other ordinary vertices are 1 mod 3, apart from 3 itself. Remove beta, leaving the downward-closed forest P'. The fixed components of P' are 3 and 313->157->79, since 626 divides 5^e+1 and supply is unique. Let E={3,79,157,313}. Put T0=2-2^-90. The exact balance and a>=2^20,e>=41 give T0<F(P)<2, where F(S)=prod_(p in S)(1+1/p).

The preceding proof and exact audit enumerate 110481408 possible prefixes P' intersect [1,B], B=10000, including all eligible actual prefixes. Of these 1667 survive its all-size bounds. We independently reran the prior two algorithms; this work operates on those 1667, not on an arbitrary sample of them.

## M1. Complete compatible packing at the second cutoff

Take C=200000 (the earlier parent cutoff). For every admissible p<=C outside E compute its entire ordinary descendant closure A(p), rejecting repeated ordinary factors, overlap of children, forbidden vertices, and incompatible fixed components. The supply graph is descending and unique, so these closures are finite. Two closures intersect iff their leaf sets intersect. The prior and new implementations compute 567 admissible vertices in this range, with 12 leaves <=B and 9 additional leaves in (B,C].

Fix an actual prefix at B with optional roots R (the maximal vertices of its components outside E), whose full product including E is f. In any actual extension through C, the intersection of a component A(p) with [1,B] is a union of **whole** components A(q), q in R. Indeed, if it contains a descendant of a low component, unique parentage forces the entire path within the already fixed low prefix to belong to the same component at C. Conversely, a high closure containing a low vertex outside the chosen low prefix cannot be included. Define E(p) to be the set of maximal low vertices within A(p), and H(p) its high vertices. Require E(p) subset R. Each q in R must be used exactly once; each high terminal leaf is optional and can be used at most once. This is a necessary exact compatibility condition, not a sufficient condition for completion beyond C.

A component option p contributes v(p)=F(H(p)). Let W=(C+2)/C. The product of an ancestor chain strictly above C is at most W by the existing Graham chain estimate. Every other high vertex lies above a terminal prime leaf >C. The exact prime-leaf sum through 10^10 plus the geometric sum for all smooth candidates beyond 10^10, as in the preceding audited report, yields

    S_C = 110846278302031 / 9437184000000000000.

This is the previous S_B minus the contributions 2/(ell+1) of the nine genuine terminal primes between B and C. The factors above large leaves are collectively at most 1/(1-S_C), by prod(1-x_i)>=1-sum x_i. The two fixed components of P' have no additional ancestors there. Thus any compatible packing Q of optional C-level roots has

    F(P') <= f * prod_(p in Q)(v(p)*W) / (1-S_C).

This includes arbitrarily large primes; it is not a cutoff on possible solutions. The number r_C of optional components is |Q|. The primary dynamic program chooses the least required low root and selects one compatible component containing it; it removes the low entries and high leaves consumed by the option. After all low roots are covered, the optional high leaves are packed independently, with the possibility of omitting each leaf. All comparisons are exact Fraction calculations. The independent verifier uses explicit complete closure sets, greatest low leaf, full component products instead of high increments, and a separate independent prior-prefix enumeration. Its maximum matches the primary maximum in every one of the 658 surviving rows and rejects exactly the same remaining 1009 rows. No approximation to the product is used in the pruning.

With K=(2^21+2)/(2^21+1), we have F(P)<=K F(P'). The exact maximum overall (within the relaxation) is about 2.0019845819750266. Of 1667 low prefixes, 1009 have maximum strictly less than T0, and are impossible throughout the stated H2 branch. The other 658 have explicit compatible C-level witnesses with exact product <2 and upper envelope >=T0. The witnesses do not prove existence of completions. The two-sided search and independent direct checks certify 657 compatible witnesses even with K replaced by 1 (the limiting beta factor, not an actual beta).

## M2/C. A finite beta bound that closes one remaining entire prefix

For a fixed low prefix let U0 denote the compatible-packing upper bound for F(P'), omitting the beta factor. If U0<T0, any actual solution must satisfy

    T0 < F(P) <= (1+1/beta) U0,
    beta < U0/(T0-U0).

This is a uniform bound on a real prime, independent of a,e,X. Among the 658 remaining low prefixes, exactly one has U0<T0; its optional low roots are

    103,2917,487,5077,397,1993,1249,5113,1999,4999,8191.

The exact U0 (see beta_certificate.json) is approximately 1.999999981153284, and the bound gives beta<=106119282. Now v2(ord_beta(2))=k+1 implies 2^(k+1)|beta-1. Since beta<=106119282, k>=33 is impossible; only k=20 or24 remains. Enumerate beta=1+m*2^(k+1) in the proven finite interval with beta=2 mod 3. There are 18 integer cases counted with their k values. Exact trial division shows 16 are composite. The only prime cases are (k,beta)=(20,23068673),(20,104857601). Direct modular order checks give v2(ord_beta(2))=16,19 respectively, not the required 21. The independent verifier checks primality by its separate prime sieve and excludes the necessary 2-part directly by modular powers. All candidates fail, so this entire low-prefix branch is excluded for all a,e,X, including arbitrarily large odd parts of a. This is the extra closure, not just a new restriction on small beta. Total new exclusions: 1010 of 1667; 657 remain.

## M/C3. Explicit limitation even with joint compatible parents and disjoint tail budgets

The new algorithm still does not prove H2. `relaxation.py` constructs a 53-prime complete compatible prefix through C, with fixed five component 313->157->79 and all other prefix vertices assigned to the binary forest. Every ordinary low/high-prefix child is supplied uniquely. It reserves the actual Mersenne prime leaf ell=524287 exclusively for the five-side high tail. Its factor is accounted for only once: the binary tail sum is S_C-2/(ell+1). Using the limiting beta factor 1 on the binary side, let f2 be the binary prefix product, U2=f2 W^r/(1-S_binary), and let l5=(320/313)(ell+1)/ell, u5=(320/313)(ell+1)/(ell-1). The latter two numbers are the lower and upper ratio bounds if this reserved leaf is counted and its ancestor chain is relaxed to its Graham envelope. The exact resulting open interval for the limiting transfer T_X is

    82050759/41943040 < T_X < 164101831/83886080

(approximately 1.9562425374984742 to 1.956246268749237). In particular no high leaf is double-counted between the two sides in this relaxed budget. One interior transfer is X=1253345,Y=2910176; exact integer powers verify 2^Y<5^X<2^(Y+1) and the strict bounds even after the original source correction factors (a>=95 so 2^-a<=2^-95; e>=41). The explicit test uses a=2^33, e=5013388=4*1253347. Local ordinary root tests through C are satisfied: for a=2^k,k>=33 no binary source root can be <=C; for e=4q, prime q>C, an ordinary root p<=C must have ord_p(5)=8, since 8q>p-1, and therefore p=313. The selected exponents meet the displayed parent filters. The exact tested transfer and prefix satisfy the necessary ratio and valuation inequalities, not the complete source factorizations.

Irrationality of log_2(5) implies density of the fractional parts of X log_2(5), so this open interval has infinitely many interior T_X. Restrict to a compact subinterval and choose primes q>C,X and k>=33 large enough that e>=X, a>=Y and the positive source error terms are smaller than the uniform interval margins. Thus the particular joint-prefix and disjoint-tail *relaxation* still permits arbitrarily large transfer and exponents. The high-parent completions beyond C, the existence of the real exceptional source prime, and the exact source products have NOT been constructed. The reserve-leaf model is not a genuine unitary perfect number or a counterexample to finiteness. This is a precise negative diagnostic of the current method, not a proof of divergent solutions.

## Reproduction and status

`bash RUN.sh` uses Python 3.10+ stdlib and the pinned prior scripts (copies in prior/). It reruns both prior independent algorithms as part of the new audits. The primary exact maximum uses 19629 DP states; the two-sided search visits 36725 nodes (1010 under-bound, 8694 over-bound, including separate limiting-beta checks). Independent maximum: 19549 DP states and 10 high-only states. Direct witness checks: 1315, including 657 limiting-beta witnesses. All exact results in verification.json, interval.json, beta_certificate.json, relaxation.json, and independent.json. `RUN.sh` verifies output hashes on a second run. The large JSON files are retained in the local archive; public summaries alone are not full raw logs. No lean/lake executable in this environment. BetaCap.lean is an uncompiled candidate for the rational arithmetic implication only; new kernel-accepted declarations 0, no axiom audit, no new axioms or sorry in the candidate. No change to official assignment, lease, beat/note, or submission.

Next: the 657 remaining prefixes still require genuine arithmetic restrictions on the complete source products and high-parent completion; another increase of a cutoff is not a proof of termination. Original H2 absolute a bound remains O.
