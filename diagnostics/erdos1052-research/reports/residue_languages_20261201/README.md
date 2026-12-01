# Erdős 1052 H2 — divisibility languages and explicit finite resolution (2026-12-01 JST)

Research only; original H2 remains unproved. Target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Latest shared ledger read succeeded after HTTP 429 retries, blob `00f00853d74db21eb4651516bdc56d28fea8abb0`, sections 15–17. Prior M25–26 and C13–14 are not counted as new. Manual phase9 is 66 files/293 distinct audited declarations. Manual reduction R2 at commit `3fcc99e08f810e63d629b551344830161f348bc3` has two unresolved hypotheses (bounded L; bounded K conditional on L). Ledger §17 says the single-file submission branch exists, but upstream PR was not created (403), and whole-file checker was not run because ancestor build stopped. No change of assignment or official submission here.

## 1. Exact forest definitions

Use the positive-exponent ExactData(a,e,P) identity

    (2^a+1)(5^e+1) product_P(p+1) = 2^(a+1) 5^e product_P p.

P consists of distinct ordinary primes (not 2 or 5). The children of p are all ordinary prime divisors of p+1. Exact balance implies one supplier for each ordinary prime, all children in P, and strict descent. L is the actual leaf count, B the number of branch vertices, r0 the root count; B+r0<=L. A unary vertex has one ordinary child. Its smooth multiplier is 2^h 5^t, h>=1, t>=0. A pure unary vertex has t=0. Existing K29–30 and the explicit exponent bound K20 remain applicable with their original hypotheses.

## 2. A divisibility-language obstruction (paper theorem)

Let d>=3 be odd, and choose any prime r dividing 2^d−1. Such r exists, is odd, not 3 or 5, and r>=7 (orders of 2 modulo 3,5 are 2,4). If d divides h, then 2^h=1 mod r. For successive pure unary primes in the upward direction with q+1=2^h p we therefore have q=p−1 mod r. No fixed value or finite alphabet of actual h is required. In any block of consecutive such unary parents, the residues decrease by one. A block with no prime r has length <=r−1: any r consecutive primes would include a multiple of r. The only possible block containing r has length <=2r−1, by applying the same argument on each side of r. All vertices are distinct.

Let N_d count pure unary vertices with d|h, and W_d count all other unary vertices, including mixed ones. Maximal unary paths are at most L+B, since their bottom children inject into nonunary vertices. Removing W_d vertices leaves at most L+B+W_d blocks. At most one contains r. Thus, for every finite exact forest,

    N_d <= (r−1)(L+B+W_d)+r.

This is an unconditional necessary count inequality for every chosen d,r, not a global upper bound on N_d without controlling W_d. In particular, no infinite pure upward prime ray can eventually have all its h divisible by a common odd d>=3. Arbitrarily many distinct actual h may be permitted by this condition.

## 3. Broader finite residue certificates (exact computation)

Use moduli 7,11,13,17, product 17017; orders 3,10,12,8; lcm 120. The 7425 states avoid 0 and −1 modulo every prime. A label h gives x→2^h*x−1 whenever the target stays in the state set. Every cyclic SCC with exactly one internal outgoing labelled edge per vertex is a simple directed cycle. This is the previous M25 criterion with a different modulus and new coverage on both classes.

For each of c=1,3, the 30 residues h=c mod4 in [1,119] give 435 unordered distinct pairs. Complete classification using iterative Kosaraju (C++) and independent iterative Tarjan (Python), with edge/rank and cycle checks: 52 pairs pass in each class. Of the 52, 45 have both labels divisible by 3 and are already excluded by the mod-7 descent. The 7 nontrivial pairs in each class are:

- c=1: (9,101), (17,93), (21,73), (21,89), (33,77), (41,69), (73,117).
- c=3: (3,47), (19,111), (27,103), (31,99), (43,87), (47,99), (51,79).

All 870 classifications agree independently. These pairs permit any two fixed actual exponents with the corresponding distinct residues mod120, not multiple actual exponents per residue. Prior pairs (3,7),(3,31) mod360 remain valid via M25; they are not new. All triples/quads that passed the secondary C++ test contain only labels divisible by 3 (120 triples and 210 quads per class); no additional triple result is claimed beyond divisibility mode. The exploratory product-lifting tests of old negative pairs (1,5),(1,9),(3,11), using additional primes 31,41,73 where size permitted, still retained branching SCCs; skipped larger stages are not exhaustive tests or proofs of impossibility. The lifting proof: an infinite lifted walk projects to a walk eventually within one cyclic SCC; a deterministic projected component cannot acquire two internal label choices upon lifting. Only internal edges of branching components need further investigation.

## 4. New combined complexity D_new

For each exact solution separately, choose one mode in each odd class c=1,3:

- representative mode: no, one, or two actual positive odd h in class c, with two allowed only if their distinct residues form a certified pair in §3 or prior M25;
- divisibility mode: choose an arbitrary odd integer d>=3, with no bound on d and no restriction on the number or size of h divisible by d in class c.

A unary vertex is bad if t>0 or if h is odd and not permitted by its chosen class mode. All even h with t=0 allowed. D_new is the minimum number of bad vertices. This includes prior D* choices and thus D_new<=D*. The inclusion is strictly broader at the level of allowed exponent words, e.g. 100 distinct h=3+12j are all admitted by d=3, while two representatives can cover at most two. This is not an assertion that a prime forest realizing those exponents exists. For a finite forest, checking divisor modes needs only prime divisors of observed h: a common divisor d can be replaced by any prime divisor of d without decreasing coverage.

**Theorem (paper proof): For every L0,D0, there is an explicit finite A(L0,D0) such that any positive-exponent exact balance with L<=L0 and D_new<=D0 has max(a,e)<=A(L0,D0).** No upper bound on d or representative values is imposed. Here is a finite recursion, strengthening the previous effective-but-implicit König argument.

## 5. Event count

Choose modes witnessing D<=D0. Mark leaves and branches, all bad unary vertices, all remaining even-h unary vertices, and the parent endpoint of every edge joining two remaining odd-h unary vertices whose h mod4 differs. In representative mode mark the least prime vertex at which each permitted actual h occurs, if any; in divisibility mode mark the least permitted odd unary vertex, if any. There are at most four of these last markers (two per class).

Maximal good unary blocks are at most L+B+D<=2L+D. In each, if the child is >3, mod3 shows an even h is possible only before an odd or even step that has already produced state 1: if h odd, p=q=1 mod3; if even, child p=2, parent q=1 mod3. The exceptional first child 3 can permit one additional even step. Thus even good vertices <=2(2L+D), a deliberately conservative bound. Splitting at even vertices leaves at most 3(2L+D) good odd blocks. Every pure unary vertex in such a block is >5 and has residue 1,2,3 mod5. The allowed transitions are 1→1 (class 1), 1→2 (class 3), 2→3 (class 1), 3→3 (class 3). The labels on consecutive transitions change at most three times, and the initial unary vertex's own label adds at most one. So at most four class switches per odd block. The total number C of distinct marked vertices satisfies

    C <= 2L + D + 2(2L+D) + 12(2L+D) + 4 = 30L+15D+4.

All these statements are for actual complete forests; closure and unique parent ensure the path counts.

## 6. Finite count in a mark-free interval

Fix H>=20, U>H. If (H,U] has no marked vertices, all new vertices are pure odd unary good vertices. Their downward paths reach old prefix roots, hence at most L paths; if the old prefix is empty, no unmarked new vertex is possible. Each new path stays within one mod4 class because class switches are marked. Write its increasing vertices p_1,...,p_k, with child p_0<=H for p_1. Every new vertex's child except possibly the first exceeds H.

Divisor mode: if the class is present, its least permitted occurrence lies <=H, since that occurrence is marked. Its h is a multiple of d, so choose r|2^d−1 with r<=2^d−1<=2^h−1<=H. For i>=2 the state p_i avoids 0,−1 mod r; its child is a prime >H and the multiplier is pure 2. Each new edge decreases residue by 1, so at most r−2 vertices with i>=2 and k<=r−1<=H. This bounds the count, not the size of vertices: individual h may be arbitrarily large.

Representative mode: each actual multiplier in the interval has occurred <=H (first occurrence marked), hence <=H+1. The second vertex p_2, if any, is <=X=H(H+1)^2. All later state vertices p_i (i>=2) avoid 0,−1 mod the relevant graph's primes (largest 19<=H); all transition labels allowed. A single representative gives a deterministic graph as well. In a cyclic SCC of at most N=126225 states, with initial prime b, the unique internal cycle word of length l<=N repeats. A complete period gives an affine map b→M*b−A, M a power of 2. It is a permutation modulo b, so after at most b periods a subsequent prime is a proper multiple of b, contradiction. Thus there are <N*b internal steps before leaving that component or ending; allowing one exit gives <=N*b+1 steps. An acyclic singleton permits at most one exit. SCC rank increases on exit, so at most N visits. Put T_H(x)=x(H+1)^(N*x+1). Each visit's endpoint (including an exit) is <=T_H(b), and the entire path is bounded in size by T_H iterated N times at X. Therefore the number of distinct vertices in it is at most this number as well. Set

    Bstar(H)=T_H^[N](H(H+1)^2).

It is >=H and works for both modes, including paths of length 1. In total a mark-free interval has <=L0 Bstar(H) new vertices. The essential point is the separate divisor and representative estimates; no height bound was assumed for a divisor-mode vertex. The class-switch markers prevent a huge divisor-mode vertex from invalidating the starting-height bound of a later representative-mode segment.

## 7. Explicit exponent bound via existing K30

K30 (previously kernel checked, not new here) gives: if R is the product of the roots of P∩[1,H], max(a,e)>=2R²+16 forces a prime in (H,2^(2R²+16)]. The prefix has at most L0 roots (each contains a distinct actual leaf), so R<=H^L0. Write

    G(H)=2^(2H^(2L0)+16),
    U(H)=G^[L0 Bstar(H)+1](H),
    C0=30L0+15D0+4,
    H_0=20, H_(i+1)=U(H_i),
    A(L0,D0)=ceil(log2 H_(C0+1))−1.

Here f^[j] means j-fold iteration. If max(a,e)>=ceil(log2 U(H)), each of the L0 Bstar(H)+1 successive disjoint G intervals forces a distinct new vertex. A mark-free (H,U(H)] would contradict §6. If max(a,e)>=ceil(log2 H_(C0+1)), all C0+1 disjoint U intervals contain marks, contradicting §5. This proves the stated cap. All functions use explicit finite integer operations (and ceil log2 of a positive integer). No giant integer evaluation or practical small bound is claimed. The argument retains all exact balance hypotheses and works uniformly even when the divisor d and chosen representatives vary between solutions. L0=0 yields no nonempty forest; the H2 domain has L>=5, so assume L0>=1. The new theorem does not show L or D_new bounded without hypotheses. On bounded-L exact solution classes D_new bounded is sufficient for K bounded via this cap and |P|<=a; K bounded implies D_new bounded since every bad vertex with h odd not covered is either h!=1 or can be covered by choosing h1=1, and mixed vertices have M!=2. Thus it is a reformulation of the remaining conditional problem, not a solution of it.

## 8. Executed checks, status

- `g++ -std=c++17 -O3 classify.cpp -o classify; ./classify 120 > certificates120.csv`; the C++ SCC implementation covers all 870 pairs, and secondary triple/quad tests after pair pruning. `python audit.py > result.json` independently checks the full pair classification by iterative Tarjan, edge rank, internal cycle counts, and computes structure statistics. `recurrent.py` supplies the independent graph implementation. Optional negative-control lifting: `g++ -std=c++17 -O3 lift.cpp -o lift; ./lift 1 5; ./lift 1 9; ./lift 3 11`.
- Exact input is copied from modular_scc_20261201.zip (previous 68-prime conditional prefix + 69 single-prime extensions). All 70 sets and the three genuine controls (a,e)=(2,1),(6,1),(18,4) checked by exact trial division, child closure and parent uniqueness. All 3 controls satisfy full balance and are outside H2 e>=41. Six d values per set, 438 divisibility block/count regressions. For all sets the event bound is checked. Base D*=D_new=15, L=27, 46 marked vertices in chosen modes; none of the 69 extensions improves D* this time. No H2 branch is closed; 69 are conditional only. No finite tests are presented as verification of universal theorems.
- `Erdos1052DivisibilityRay.lean` contains four arithmetic candidate declarations and print-axioms commands. Lean/lake/pinned Mathlib unavailable in this environment. No kernel run or axiom audit, no new checked declaration count. The full graph and cap theorem are paper proof + exact finite certificates, not Lean-checked.
- Original H2 remains open. Next priority: use complete source arithmetic to bound L or the distribution of nondivisible/nonrepresentative odd valuations, rather than keep enlarging local residue graphs. Latest manual R2 has two unsolved children; do not acquire them or change assignment. No official note/beat/lease operation. GitHub API synchronization may be transiently rate limited; pending section retained if not written.
