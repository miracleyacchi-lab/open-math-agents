# Erdős 1052 — high-dyadic two-source prefix certificate (2026-12-02 JST)

M = mathematical proof; C = exact computation; P = uncompiled Lean candidate; O = open. Original H2 is unchanged and remains open. Start research index blob f0a47c56838072f5e4552ef33503f91536e0be74, ledger 7477664aa70abdfff37ce11a13574570265abe82, previous packet-child-cap report 034ff10411a2e33ac8c48ddfac8a477186456c4b. Parent source pinned blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 at upstream a281424dd2b3c2298ce896065a48a01f50f853e5. Existing unique supply K05/K06, exact forest, and prior parity exclusions used as inputs, not re-counted. No new lower-bound campaign. The work tests a full parity branch by a uniform tail bound, and documents why the resulting relaxation does not yet close it.

## 1. Scope and main theorem (M/C)

Assume the exact H2 balance (E), with 4|a and e=4u, u odd. Its dyadic filters give v2(a)>=20. Every ordinary root p of 2^a+1 has v2(ord_p(2))=v2(a)+1 and hence p>=2^21+1. The binary source is 5-free and is 2 mod 3. Thus some ordinary binary root beta is 2 mod 3. By exact unique ordinary supply, beta is the only such prime anywhere in P (since beta+1 supplies 3). Remove beta. In the resulting downward-closed forest 3 is parentless. The fixed five-source tree 313 -> 157 -> 79 follows from 626|5^e+1 and unique supply; no other vertex can supply any of these three primes. The remaining vertices are 1 mod 3. There are no binary roots below B=10000. Removing beta contributes a factor at most K=(2^21+2)/(2^21+1).

**Conclusion:** in this entire H2 branch, the only ordinary prime <=10000 dividing 5^e+1 is 313. Equivalently, if an H2 candidate with e=4 mod 8 has any nonbase five-source root <=10000, the whole 4|a branch is impossible, without an upper cutoff on a,e,X or forest size. This does NOT bound a in the a=2 mod 4 branch, and does not eliminate the full e=4 mod 8,4|a branch. An unbounded sequence can have all nonbase source roots beyond 10000.

## 2. Complete prefix and tail inequality (M)

Let P' = P\\{beta}, B=10000, C=200000, M=10^10. The fixed set is E={3,79,157,313}. Compute all admissible ordinary primes p<=C with p=1 mod3 outside E, recursively in increasing p. Factor p+1 completely; reject if an ordinary child occurs with exponent >=2, is forbidden, or has an inadmissible closure, or two child closures intersect. Two complete descendant closures intersect iff their terminal-leaf sets intersect, since a common vertex has a terminal descendant. The actual vertices of P' outside E satisfy these restrictions. Each connected component of its prefix <=B has a maximal root p and consists of the complete downward closure of p. The prefix is uniquely a packing of such closures with disjoint leaf sets, plus E. Every possible actual prefix occurs in the packing enumeration, which also allows extra relaxed forests.

For each possible prefix root p, let m(p) be the least admissible ordinary parent q in (B,C] with p|q+1, or C+1 if none exists. A chain of ancestors strictly increases, with q_next-1>=2(q-1). Its product, starting at q, is bounded above by (q+1)/(q-1) (Graham telescoping chain estimate, already used in earlier work). Thus the high ancestor contribution attached to p is <=W(p)=(m(p)+1)/(m(p)-1). This is safe also if p has no high parent after removing beta. If p is a known actual source root, its high-ancestor factor is exactly 1. Fixed vertices E have no high ancestors in P'. Overlaps between counted chains only enlarge this upper bound. Every other high vertex lies above a high leaf. Each ordinary terminal leaf ell>B equals 2^h5^t-1, h>=1,t>=0,h+t odd. Its chain product is <=1/(1-2/(ell+1)).

Let S be the sum of 2/(ell+1) over all prime smooth leaves B<ell<=M, plus the sum over ALL (including composite) smooth candidates ell>M. The first is exactly calculated by trial division, and the second by geometric series. There are 25 prime leaves in the first range and S=4561814854302031/9437184000000000000 <1. The inequality prod(1-x_i)>=1-sum x_i bounds the contribution of every high-leaf chain by 1/(1-S). This covers all primes beyond the numerical cutoffs without assuming a size bound. Therefore if F_B is the prefix product and R its optional prefix roots,

    F(P) <= K * F_B * prod_(p in R) W(p) / (1-S).

The exact balance gives F(P)=2/[(1+2^-a)(1+5^-e)]>2-2^-90, using a>=2^20 and 5^41>2^95; also F(P)<2. A branch is rejected if F_B>=2 or its upper envelope is below 2-2^-90. Packing count and maximum remaining weight are computed by recurrence on the unused leaf set: omit its least leaf, or select one closure containing that leaf whose leaves are still available. All comparisons are exact fractions. The reverse-greatest-leaf version provides independent verification. For every rejected partial packing the entire subtree is counted exactly by the separate counting recurrence. These finite searches prove an all-size envelope certificate, NOT H2.

## 3. Exact source coupling (M/C)

There are 109 admissible optional roots and 12 eligible low terminal leaves. Of 110481408 packings, 110479693 are below the lower target even with all infinite tails, 48 overshoot 2, and 1667 survive. The 5894 visited nodes of the forward search and 77735 of the independent reverse search are not the number of full packings. For each ordinary prime p<=B, ord_p(5) is computed exactly. Only orders 8m with m odd can divide a source 5^(4u)+1 (more precisely p divides it iff m|u). If m|u, all low primes with orders 8d for d|m are forced true roots and cannot be internal or absent. Remove their W factors from the envelope. Of the 97 possible m groups, only these have any surviving packings:

| m | mandatory roots | survivors |
|---|---|---:|
| 1 | 313 | 1667 |
| 9 | 73,313 | 100 |
| 213 | 313,5113 | 712 |
| 249 | 313,1993 | 1063 |

The last three m are multiples of 3, but H2's d=12 exclusion implies 3 does not divide u. This proves the conclusion in section 1. The counts are not solution counts, and the rows need not be disjoint. The mandatory-root test only imposes orders dividing m, making its envelope safe for arbitrary other divisors of u. It is not an exhaustive enumeration of u itself.

## 4. Rigorous limitation of the relaxation (M/C)

Take the surviving prefix whose support is

    3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,997,1249,1279,1459,1993,1999,2557,4999,5113,5119,8191.

Give 313,157,79 to D5, and all others to D2. This satisfies complete local downward closure and source-root uniqueness through B for every a=2^k,k>=33, e=4q with q prime >18013 (all displayed H2 exponent filters also hold). Indeed ord_p(2)<=p-1<10000, so no low binary source root, and for p<=B the 5-order condition forces precisely 313, because q>18013. The unsupplied low roots are not asserted to have actual high parents. The exact prefix ratio is <2, and the total upper envelope exceeds 2. This is a local relaxed model only.

Write f_i for the prefix product of source i and U_i for its upper envelope. The fixed D5 has f5=320/313 and U5=f5/(1-S); U2 includes K and the ancestor factors of all optional roots. Independently allowing all high leaves on each side overestimates their contributions, so this is a relaxation, not sufficiency. The original balance requires Y=floor(log_2(5^X)), T=5^X/2^Y, F2=T/(1+2^-a), F5=2/[T(1+5^-e)]. A nonempty open interval of T even satisfies BOTH individual relaxed bounds, for all a>=2^20 and e>=41:

    lo=max(f2*(1+2^-95), 2/U5)
    hi=min(U2, 2/[f5*(1+5^-41)])
    lo=2952410743950603464297/1509949440000000000000
    hi=2846718416549265384674072265625/1455191522836685180664062500032.

lo~1.955304373602472 < hi~1.95625. Exact example X=2224,Y=5163 yields T strictly inside, prefix t2=20,h5=6; a=2^33,e=80044 pass local source and exponent tests. Further, log_2(5) is irrational (unique prime factorization), so its positive multiples modulo 1 are dense; T_X=2^{fractional_part(X log_2(5))} visits this open interval infinitely often. Choose unbounded X along these visits, q prime >max(X,18013) and k>=33 large enough that Y<=2^k. Then even the two-source interval and prefix valuation inequalities X<=e,Y<=a, X>=20,Y>=6 survive for unbounded X,a,e. This does not show existence of genuine solutions or violate any earlier fixed-X result: exact high root/child identities, full five-source closure, and compatibility of large ancestors and leaf sets are omitted. A fixed-cutoff relaxation with an open interval cannot alone prove the desired absolute upper bound. This is the negative diagnostic, not a proof of non-finiteness.

## 5. Reproduction, limitations, references

Run `python refine.py > run.log; python verify.py > independent_verification.json` (Python 3.10+, stdlib). Both executed in this turn. SPF vs trial division, bit masks vs explicit leaf sets, t-major vs h-major geometric series, ascending vs descending leaf branching, and independent order computations agree on all 97 rows and the 1667 remaining prefixes. Exact results in verification.json and independent_verification.json. All proofs of exact closure and envelope rely on existing exact balance and chain estimate; new Lean kernel verification unavailable (lean/lake not installed), zero new accepted declarations; no axiom audit. Larger-cutoff exploratory B=100000 attempt did not complete (terminated with status 9); not used in proof. Earlier explore.py is a weaker envelope diagnostic only. No official submission, lease, or assignment changes. No claim of literature priority. Sources: shared ledger and pinned original H2 above; S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf (existing chain estimate, squarefree odd part theorem not applied to H2); Subbarao and Warren, *Unitary Perfect Numbers*, https://doi.org/10.4153/CMB-1966-018-4 (fixed number of primes theorem, not sufficient here).

Next: exploit full source-root products and compatibility of high parent/leaf assignments, not just more finite modulus sieves or transfer lower bounds. No unconditional bound on a or proof of original H2.
