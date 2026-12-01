# Erdős 1052: multiplier variation, not merely non-2 multipliers

2026-11-30. Research only; the original H2 remains open. Exact target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` is unchanged. Initial shared ledger blob `8202a621b15fca60edf6bf58eb394f8f7530bc85`; prior automatic result `7785b505e07ae064c33a03d7256d3a69cb2311aa`. Use checked K19/K20/K25/K29/K30, and M18–21, not new counts. The older multichain report's mod-5 stabilization is reused, not claimed new. No new historical priority claimed.

## 1. Definitions

Assume positive a,e and ExactData(a,e,P), i.e. ordinary primes (distinct, not 2 or 5) satisfying

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.

The children of p are all ordinary prime factors of p+1. Closure and unique supply give a complete finite forest. Set M(p)=2^h(p)5^t(p), h=v2(p+1), t=v5(p+1). L is its number of leaves, B its number of branching vertices, r its number of roots, and K its number of internal M!=2 vertices (the established K20 statistic). A unary vertex has exactly one ordinary child.

Define J to be the number of unary vertices p whose unique child q is also unary and M(p)!=M(q). This counts multiplier changes, not non-2 vertices or the size of an exponent. Define a variation-critical vertex to be a leaf, branch, unary vertex whose child is not unary, or unary vertex counted by J. Their count C satisfies

    J <= 2K, B+r <= L, C <= 2(L+B)+J <= 4L-2r+J.

For J<=2K, every changed edge has at least one M!=2 endpoint, and any unary vertex is incident with at most two unary edges. For the bound on C, the unary parents of nonunary vertices inject into the L+B nonunary vertices by unique parentage. No assumed bound on multiplier magnitudes.

## 2. A constant multiplier cannot persist from a fixed start (M)

Let b be an ordinary prime and M=2^h 5^t >=2, h>=1, t>=0. An upward path with constant multiplier has q_0=b, q_(j+1)=M q_j-1. It is strictly increasing. The map x -> M x-1 on Z/bZ is a permutation since gcd(M,b)=1. The orbit of 0 must return to 0 within b steps: by pigeonhole, two of the first b+1 states coincide; applying inverse powers yields a positive return time <=b. At that step q_j is a proper multiple of b. Therefore at most b-1 edges can be prime. If M is 1 modulo b, the period is b; otherwise it is ord_b(M), as follows from

    (M-1) q_j-1 = M^j ((M-1)b-1).

All prime path endpoints are <= b M^(b-1). This includes arbitrarily large mixed multipliers, not only 2 or 8. For the forest application, if b is unary, M(b)=(b+1)/child(b) <= b+1.

## 3. Explicit conditional theorem using J in place of K (M)

Let H>=2. If there is no variation-critical vertex in (H,U], every p<=U in P descends through consecutive equal-multiplier unary edges to a variation-critical vertex b<=H (strict descent). For a nonempty stretch, b is unary: a unary vertex directly above a nonunary child would itself be critical. Every multiplier on the stretch equals M(b)<=H+1. By Section 2 all p<=U are <=

    Cstar(H)=H*(H+1)^H.

Assume L<=L0 (L0>=1) and J<=J0. Set H_0=2 and

    H_(i+1)=(16 L0+9) Cstar(H_i)^(2 L0),
    N=4 L0+J0+1.

If max(a,e)>=ceil(log2 H_N), every one of the N intervals (H_i,H_(i+1)] contains a variation-critical vertex. Indeed, otherwise the cutoff prefix S=P intersect [1,U] for U=H_(i+1) is supported on primes <=Cstar(H_i). Its root product R is <=Cstar(H_i)^L0 (prefix roots<=prefix leaves<=actual leaves). The checked K29/K30 reduced fraction has a strict gap >=1/(4R^2) to either target t(2^a) or t(5^e), where t(z)=2z/(z+1). Choose the target whose other exponent is >=ceil(log2 U). The established leaf-count tail gives F(P)-F(S)<=4L0/U, the source error <=2/U, hence its gap is <=(4L0+2)/U < 1/(4Cstar(H_i)^(2L0)), contradiction. But C<=4L+J<=N-1. Thus

    max(a,e) < ceil(log2 H_N).

No large tower evaluated. This theorem has no K bound, no restriction on multiplier magnitudes, and no e residue restriction; it is still conditional on L,J bounds, not an unconditional H2 proof. If both sources are nonempty (as in H2), r>=2 permits N=4L0+J0-3 instead. On a class with bounded L, uniform J boundedness is equivalent to uniform K boundedness: one direction J<=2K, the other by this new cap and K<=|P|<=a. In an unbounded-exponent sequence with bounded L, J must tend to infinity. A large K made only of long equal-multiplier blocks cannot account for escape.

## 4. Count-free resolution of the next variation-critical event (M)

Fix an actual complete prefix S=P intersect [1,H], its roots b, and u=sum v2(p+1), v=sum v5(p+1). No total leaf or change bound is required. If no variation-critical vertex in (H,U], each new vertex in P intersect [1,U] belongs to an equal-M(b) extension of an old unary root b. Nonunary old roots cannot extend. For each unary root enumerate q_0=b, q_(j+1)=M(b)q_j-1 until a composite, excluded prime 5, or missing vertex <=H. Section 2 guarantees termination. Allowing an uncertified prime to pass a finite sieve or retaining incompatible independent rays is safe overenumeration; all actual choices are included.

For each vector of retained lengths j_b, the extended prefix ratio is

    F=2^(u+sum j_b h_b) 5^(v+sum j_b t_b) / prod_b q_(j_b).

Discard F>=2. For each remaining F use the exact discrete gaps to t(2^a) and t(5^e), with a>=max(1,u+sum j_b h_b), e>=max(1,v+sum j_b t_b) (and e>=41 when applying original H2). The gap to t(z) is positive iff z>F/(2-F), so the smallest eligible power gives the strictly positive minimum. Let delta be the minimum over choices and both bases. K25 gives the tail [4(m+1)^2+8]/2^m. For 2^m>H and [4(m+1)^2+10]/2^m<delta, max(a,e)>=m forces a variation-critical vertex in (H,2^m].

Consequently, in any diagonal prime-membership limit of actual solutions with max(a,e)->infinity, there are infinitely many variation-critical vertices in the *limit itself*: every fixed prefix stabilizes and forces one in a further fixed finite interval. Critical status depends only on a vertex and its ordinary child's successor factorization. If the limit has finitely many leaves, it has finitely many branches (each finite descendant-closed prefix has <= that many leaves), hence finitely many unary parents of nonunary vertices; infinitely many actual changes J remain in the limit. This improves M20's non-2 critical conclusion. No claim that such a limit is impossible.

## 5. A more flexible sufficient condition, even with variable dominant exponents (M)

For each forest choose any positive odd h1=1 mod4, h3=3 mod4, which may vary between solutions and be arbitrarily large. Mark a unary vertex bad if t>0, or if its h is odd and not equal to the chosen representative of its mod-4 class. Even h is unrestricted. Let D be the number of bad unary vertices.

A contiguous block of good unary vertices has at most 5 changes. To prove it, read upwards. Each good vertex is >5 (it has an ordinary child and is not 5), and since its multiplier is a pure power of 2, its residue mod5 belongs to {1,2,3}. Both adjacent vertices are nonzero mod3. For an upward step q=2^h p-1, odd h requires p=q=1 mod3; even h requires p=2, q=1 mod3. Thus there is at most one even-h edge, at the beginning. After this all h are odd. The mod5 transitions are exactly

    state 1: class 1 -> 1, class 3 -> 2
    state 2: class 1 -> 3, class 3 forbidden
    state 3: class 1 forbidden, class 3 -> 3.

The odd edge labels therefore consist of a class-1 loop block, at most the two transitions 1->2->3 (labels class 3 then class 1), and a class-3 loop block, with at most 3 changes. Within each loop the actual h is constant by the representative choice. The possible first even edge and the initial vertex's label each add at most one change. This proves <=5 changes; empty blocks and shorter chains are included. No assumption on e parity or bound on even h is needed.

The number of maximal unary chains is <=L+B, by injecting their bottom vertices into their nonunary children. Removing D bad unary vertices leaves at most L+B+D good blocks, and edges touching a bad vertex number <=2D. Hence

    J <= 5(L+B+D)+2D <= 10L+7D.

By Section 3, bounded L and D imply an absolute bound on max(a,e), independent of the values h1,h3. In particular, taking h1=1,h3=3, bounded leaves and bounded number of mixed or high odd-exponent unary vertices suffice; all even powers are allowed. A weaker simpler corollary is bounded L and bounded number of internal multipliers outside {2,4,8,16}. If e is fixed, mixed vertices are bounded by the e-budget. In an escape sequence with bounded L, even after choosing the most frequent odd h in each class, the count of remaining bad unary vertices must diverge. The prior fixed-mod-4 stabilization in the multichain report is used, not re-counted. This does not show D bounded.

## 6. Executed integer and rational checks (C)

Run `python variation.py conditional_inputs.json > result.json` followed by `python independent.py result.json conditional_inputs.json`. Python standard library only. Generator and independent checker use different trial division implementations, and independently enumerate extension choices and calculate gaps. Two generator runs byte-identical. The period test compares direct affine modular return and multiplicative-order formula for 2,490 pairs (ordinary prime b<=1000, 15 even {2,5}-smooth multipliers <=200). Max observed period 982. Complete exact traversal of paths using multipliers 2,4,8,16, starting ordinary primes <=100000: 9,590 starts, 6,230 edge occurrences (counting distinct paths/starts), maximum 7 edges, maximum endpoint 697,212,343. Smaller cutoffs (100,1000,10000) maxima respectively (6,1281463),(6,1281463),(6,21126583). All traversed primes for these small-multiplier enumerations proved by trial division. These finite measurements are not the proof of Section 3. The 11 prefixes of actual a=18,e=4 control are outside e>=41. The full control has L=4,K=2,J=1.

Conditional 68-prime input and 69 one-prime extensions come from the prior verified conditional inputs, not an exhaustive H2 search. The base prefix has L_prefix=27,B_prefix=0,K_prefix=23,J_prefix=15, variation-critical=60, and no variation-preserving extensions. These prefix leaf/branch counts are not universal bounds on the completed solution. Across the 69 extended prefixes: K=23..24,J=15..16, 71 total relaxed length choices and all 71 retained, 67 branches have no variation-preserving extension, 2 have a potential one-edge extension. Variation-resolution m=40..43. No branch is eliminated; remaining 69 is unchanged. Prime stops are certified by proper divisor, Fermat failure (never Fermat success as primality), excluded 5, missing prefix, or nonunary root. The independent checker verifies all stops, all retained length choices and gaps, prefix structural counts and small-multiplier traversal, not the proof of the original conditional input completeness.

## 7. Lean/status

`Erdos1052MultiplierVariation.lean` has 8 standalone arithmetic proof candidates (affine shift identity/iteration, mod3/mod5 transitions, cardinality arithmetic). No placeholder or added axioms in the source. Lean/lake and pinned Mathlib were not available in this execution environment. These declarations and the entire forest/finite-orbit lifting above are not claimed Lean kernel checked. Run `lake env lean /path/to/Erdos1052MultiplierVariation.lean` in the pinned Lean4.33.1/Mathlib environment; verify all 8 axiom reports. Existing K20/K25/K29/K30 remain valid with their recorded scopes. No addition to the existing checked count. Original H2, uniform L bound, L bounded implies J or D bounded, general L5>=3 all remain open. No official submission, beat/note, lease or problem assignment change.
