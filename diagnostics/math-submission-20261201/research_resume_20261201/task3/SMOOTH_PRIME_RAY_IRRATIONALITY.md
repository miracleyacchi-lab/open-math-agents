# Every prime ray has an irrational normalized limit

Date: 2026-12-01. Research result for the original Erdős 1052 H2. This note proves an elementary mathematical theorem; it does not claim a Lean kernel check or completion of the original H2. The earlier denominator-restricted argument is in the restored `source/erdos1052_mixed_ray_proof.md`, Sections 3–5. Its complete hypotheses are retained in Corollary 2 below, and Theorem 1 strengthens them.

## 1. Definitions and theorem

Let p_0,p_1,... be primes and let m_i, i>=1, be integers satisfying

    m_i >= 2,       p_i + 1 = m_i p_(i-1).

Put A_0=1 and A_n=prod_(i=1)^n m_i. The recurrence gives

    p_n/A_n = p_0 - sum_(i=1)^n 1/A_i.

Since A_i>=2^i, this decreases to a positive number

    q = p_0 - sum_(i>=1) 1/A_i >= p_0-1 > 0.

Also p_i>p_(i-1), so all the primes are distinct.

**Theorem 1.** The number q is irrational. Consequently the convergent infinite ray product

    prod_(i>=1) (1+1/p_i) = p_0/q

is irrational as well. The exact finite identity is

    prod_(i=1)^n (1+1/p_i) = A_n p_0/p_n.

The same holds for the product starting at i=0, since the extra factor 1+1/p_0 is a nonzero rational. If the ray is restarted at index N, its new multiplier product is B_n=A_(N+n)/A_N and its normalized limit is

    lim_(n->infinity) p_(N+n)/B_n = A_N q.

The product over the vertices strictly above p_N is consequently p_N/(A_N q). Thus every deletion of a finite initial segment preserves irrationality in precisely the way used below.

No restriction on the prime factors or size of the multipliers is required. No congruence condition modulo 3 is required. The denominator of a hypothetical rational q may be arbitrarily large and its numerator is unrestricted.

## 2. Rationality first bounds the multipliers, then normalizes the denominator

Assume for a contradiction q=C/D with positive coprime integers C,D. The unnormalized remainders

    r_i = D p_i - C A_i = D sum_(j>i) A_i/A_j

are integers satisfying 1<=r_i<=D and r_(i+1)=m_(i+1)r_i-D. Therefore

    m_(i+1) = (r_(i+1)+D)/r_i <= 2D.

Thus hypothetical rationality itself confines every multiplier prime factor to the finite set S of primes at most 2D. Since p_i grows strictly, it is outside S for all sufficiently large i. A positive integer is S-smooth if all its prime divisors belong to S; it is S-free if none does.

Let T be the subset of S whose cumulative exponents in A_i are unbounded. Equivalently, s belongs to T if s divides infinitely many m_i. The set T is nonempty: otherwise every prime in the finite set S would divide only finitely many m_i, contradicting m_i>=2 for every i.

For every s in S minus T there is a last multiplier divisible by s. Thus, after a finite index, all multipliers are T-smooth.

Set

    G = prod_(s in T) s^v_s(D),       D' = D/G.

Choose N sufficiently large that:

* all p_i, i>=N, are outside S;
* all m_(i+1), i>=N, are T-smooth;
* for every s in T, v_s(A_i)>=v_s(D)+1 whenever i>=N.

Then G divides A_i, each s in T divides A_i/G, and D' is T-free. Define, for i>=N,

    z_i = (D p_i - C A_i)/G = D' p_i - C(A_i/G).

These are integers. The tail formula gives

    z_i = D' sum_(j>i) A_i/A_j,       0 < z_i <= D'.

For s in T, reduction modulo s yields z_i = D' p_i mod s, which is nonzero because D' and p_i are both T-free. Thus every z_i is T-free. Finally,

    z_(i+1) = m_(i+1) z_i - D'.                 (1)

This is the entire normalization needed for arbitrary rational C/D and arbitrary integer multipliers.

## 3. The missing reverse uniqueness

Consider the finite set

    Z = {z in {1,...,D'} : z is T-free}.

An allowed edge z -> w has w=mz-D' for a T-smooth integer m>=2. Its target determines its predecessor uniquely: factor

    w+D' = m z.

Because z is T-free and m is T-smooth, necessarily

    m = prod_(s in T) s^v_s(w+D'),
    z = (w+D') / prod_(s in T) s^v_s(w+D').     (2)

Thus every vertex of this finite directed graph has at most one incoming edge. No size bound on D' is used.

For completeness, every infinite path in a finite directed graph of incoming degree at most one is eventually periodic. Let R be the set of vertices visited infinitely often. After a finite index the path stays in R. Every w in R has its unique predecessor in R. Conversely, every z in R has a successor w in R. Therefore the predecessor function maps the finite set R onto itself, so it is a bijection. Its inverse uniquely determines every next vertex, and the path eventually traverses one of its cycles. Formula (2), or m=(w+D')/z, then makes the multiplier sequence eventually periodic as well.

This proves the periodicity claimed in the earlier mixed-ray note for every D, without its finite denominator enumeration.

## 4. Periodic multipliers contradict primality

Choose an index i after the start of the multiplier period, and let its length be r>=1. Composing one period gives

    p_(i+(k+1)r) = M p_(i+kr) - c

for fixed integers M>=2 and c>=1, with M T-smooth. Since the prime p_i is outside T, M is invertible modulo p_i. The map x -> Mx-c is therefore a permutation of the finite set of residues modulo p_i. The orbit starting at 0 returns to 0 after some s>=1 steps. Hence

    p_(i+sr) = 0 mod p_i.

But p_(i+sr)>p_i and both are primes. This is a contradiction, proving Theorem 1.

## 5. Exact consequences for the existing forest reduction

**Corollary 2: all mixed 2/5 rays, and more generally all prime rays.** An infinite ordinary-prime ray with

    p_i+1 = 2^h_i 5^t_i p_(i-1),       h_i>=1, t_i>=0,

has irrational normalized limit and irrational ray product, whether finitely or infinitely many t_i are positive. The earlier restrictions that the reduced denominator be <=2000, that it be coprime to 10, that the numerator be 2/5-smooth, and that the primes eventually be 1 mod3 are unnecessary for this conclusion. Theorem 1 even removes the fixed multiplier-prime-support condition. This is a strict extension of the restored note's Section 3, not a new interpretation of its finite computation.

**Corollary 3: no rational product with only one ray and finitely many other vertices.** Suppose an infinite successor-closed ordinary-prime forest, with unique parents, consists of one infinite ascending ray and finitely many other vertices. Take a point on the ray above all off-ray attachment points. Every later ray vertex has exactly its preceding ray vertex as an ordinary child, so its multiplier is 2/5-smooth. The product over the entire support is a nonzero finite rational factor times the irrational ray product. It is irrational. Thus such a support cannot have F(S)=R for any positive rational R.

This covers both rational limiting targets used in the original H2: R=2 when both exponents tend to infinity, and R=2*5^e/(5^e+1) when a tends to infinity while e is fixed. The argument is conditional only on the already established support-limit and product-limit construction, not on a new leaf or exception bound.

**Corollary 4: at least two infinite components in a bounded-leaf rational-product limit.** Here L means the total number of leaves, not the longest-chain length denoted L in the restored mixed-ray note's Section 1. Suppose S is an infinite successor-closed ordinary-prime forest with unique parents, finitely many leaves, and rational F(S). Then S has at least two infinite connected components.

Indeed, every vertex has a descendant leaf because labels decrease strictly along children. Every component therefore contains a leaf, so there are finitely many components. A component with a root is finite, since every label is at most its root. In an infinite component, the upward parent path from each vertex is infinite. The upward paths from its finitely many leaves cover the component; connectedness and unique parents ensure that these finitely many paths merge. Above their finitely many meeting points the component is one ray, and only finitely many vertices remain outside it. If there were only one infinite component, the finitely many finite components would add only finitely many off-ray vertices, contradicting Corollary 3.

For an odd-e limit of actual balances, 3 is a permanent source root and a leaf. It is a separate finite component: 5^e+1 supplies its sole occurrence, forbidding every other vertex from supplying 3, while 3+1=4 has no ordinary child. Consequently such a bounded-leaf, infinite, rational-product limit must have at least three leaves: one at the isolated component {3}, and one in each of at least two infinite components.

## 6. New compactness corollary: bounded distance from one chain

To avoid every existing overloaded use of K and L, define

    E_off(P) = |P| - (maximum number of vertices in one ordinary-prime chain of P).

This is the off-longest-chain count called K in the restored mixed-ray note. It is not the exceptional-multiplier count K of the bounded-leaf research.

**Corollary 5.** For every fixed nonnegative integer B, there is a finite bound A_off(B) such that every actual exact balance with a,e>=1 and E_off(P)<=B satisfies a<=A_off(B). There is also a bound on max(a,e), and only finitely many actual triples (a,e,P) in this class. This assertion does not provide an explicit formula for A_off(B).

Here is the complete compactness argument for the bound on a. Suppose instead that a_j tends to infinity along balances with E_off(P_j)<=B. After passing to a subsequence, either e_j is a fixed positive integer e_0 or e_j tends to infinity. The exact product targets tend respectively to

    R = 2*5^e_0/(5^e_0+1),        or        R=2.

A prime-membership diagonal subsequence has a limit support S. Every finite prefix S intersect [1,H] is eventually the corresponding prefix of P_j. Ordinary successors and their unique supply are intrinsic finite conditions, so S retains successor closure and unique parents.

A longest chain in P_j contributes at most 2/H to sum_(p>H)1/p: its successive labels satisfy p_next-1>=2(p-1). At most B remaining primes contribute at most B/H. Therefore

    sum_(p in P_j,p>H) 1/p <= (B+2)/H.

Since F(P_j)<2, the elementary finite-product inequality gives

    0 <= F(P_j)-F(P_j intersect [1,H]) <= 2(B+2)/H.

Passing first to the diagonal limit at fixed H, and then letting H increase, proves F(S)=R. In particular no product mass is lost at arbitrarily large primes.

The support S is infinite. If e_j=e_0 and S were finite nonempty, v_2(F(S))=sum_(p in S)v_2(p+1)>=1, whereas v_2(2*5^e_0/(5^e_0+1))=0 because v_2(5^e_0+1)=1. The empty support has product 1<R. If e_j tends to infinity and S were finite nonempty, its largest prime cannot divide any numerator p+1 of F(S), so it remains in the denominator; hence F(S) is not the integer 2. Again the empty case has product 1.

Every finite prefix S_H has E_off(S_H)<=B: intersect a longest chain of an eventually matching P_j with the prefix; all intermediate descending labels stay below H, so the intersection is still a chain in S_H. For each H choose such a chain C_H omitting at most B elements of S_H. A second membership diagonal subsequence yields a subset C of S with at most B elements outside it. Any two members of C eventually occur together in C_H, so they lie on the same ordinary-parent path; the path between them is finite, lies below their larger endpoint, and is intrinsic to S. Thus C is an infinite chain. Filling in its intermediate vertices gives an ascending ray containing C, with at most B vertices of S outside the ray. Corollary 3 now contradicts the rationality F(S)=R. This proves the uniform bound on a.

Finally the exact 2-budget is |P|<=sum_p v_2(p+1)=a. Once a is uniformly bounded, e is bounded by another elementary compactness argument, so the earlier bounded-(L,K) theorem is not needed here. Otherwise choose a subsequence with a=a_0 fixed and e tending to infinity. Since |P|<=a_0, the diagonal limit S has at most a_0 vertices, and the tail bound a_0/H implies F(S)=2^(a_0+1)/(2^a_0+1). But sum_(p in S)v_2(p+1)<=a_0, whereas the target has 2-adic valuation a_0+1. This is impossible, including the empty S case. With a,e bounded, every forest root divides one of the two bounded source integers, and all descendants are smaller than their root, so only finitely many P are possible.

An equivalent useful consequence is: along any actual sequence with a_j tending to infinity, E_off(P_j) tends to infinity. For every fixed B, a sufficiently large a lies above A_off(B), so E_off(P)>B. This supplies a stronger structural necessity than the earlier fixed numerical lower bounds on E_off, while leaving all families with at least two growing independent rays unresolved.

## 7. A quantitative finite-state block lemma

The preceding proof has an elementary finite counterpart. Let T be a fixed finite prime set and D>=1. Suppose a finite prime chain p_0,...,p_n, with all p_i outside T, has T-smooth multipliers m_i>=2, and suppose there are T-free integers z_0,...,z_n in [1,D] satisfying

    z_i = m_i z_(i-1)-D.

Then

    n < D(p_0+1).                              (3)

Indeed its finite state graph has incoming degree at most one. A path can enter no directed cycle from outside: every cycle vertex already has its unique incoming edge from its predecessor on that cycle. Therefore either all visited states are distinct, or the path starts on a cycle, travels around that initial cycle, and possibly exits into a path with no repeated state. Let the cycle length be r<=D. Its multipliers repeat. The corresponding period map is an affine permutation modulo p_0, so at most p_0 completed periods can occur before a later chain value is divisible by p_0. Since all the values are primes larger than p_0, fewer than r*p_0 cycle edges can be traversed. After exiting, at most D further edges are possible without a repeated state. This proves (3); the acyclic case has n<D and is even simpler.

This is a fully proved conditional finite-block statement. It is not an explicit formula for A_off(B): its bounded, T-free remainder states must be supplied for the block in question. In the infinite proof they arise from the hypothetical rational limit and a sufficiently late denominator normalization; a uniform finite cutoff depending only on B has not been extracted here.

## 8. What remains unresolved

This theorem does not exclude two or more infinite components. An irrational factor times another irrational factor can be rational. No step above asserts a general irrationality theorem for a product of several distinct rays, and no uniform bound on L, K, J, or the multiplier-variation defect follows from single-ray irrationality alone.

The exact finite-state result is mathematical and elementary. The optional integer checker accompanying this note audits reverse uniqueness on a finite range; that finite check is not the proof of the unrestricted theorem. No Lean build has been attempted for this new result in the restored environment.

## Latest shared-ledger reconciliation (2026-12-01)

After the shared ledger became available again, the local snapshot `source/ERDOS1052_SHARED_LEDGER_20261201.md` through Section 17 was read and compared, including the original H2 definition, K20, M22–M26, and the exact R2 verification status. The local snapshot has 93,012 bytes and SHA256 `209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`. Its Git blob hash, independently recomputed from the exact bytes, is `00f00853d74db21eb4651516bdc56d28fea8abb0`, matching the upstream blob reported by the parent agent. An extra transfer newline in the first local copy was removed before this byte-for-byte check. This child agent read the shared snapshot and did not make a duplicate GitHub fetch.

The comparison preserves these distinctions:

* K20 already proves the conditional explicit bound from actual L and K caps. This note does not reprove it and its E_off compactness proof does not depend on a new Lean acceptance of the pending R2 submission.
* M22–M24 control changes in unary multipliers and deviations from selected representative exponents. M25 supplies finite modular-graph exclusions for specific exponent pairs. Their periodic-affine contradiction is an inherited ingredient, not a new claim here.
* M26 establishes conditional finiteness from bounded leaves and bounded representative-deviation count D*. It does not bound D* unconditionally. The present result instead removes all multiplier restrictions when a single ray has a rational normalized limit, and obtains a new cap from bounded E_off. These are different hypotheses; the present theorem is not asserted to subsume all of M25–M26.
* Neither unrestricted prime-ray irrationality nor the bounded-E_off finiteness theorem is recorded in the retrieved ledger. The original H2 and general bounded-L implies bounded-K problem remain open.
* Section 17 records that the one-file R2 has not passed a full assembled-file check and that official CI has not started. This paper result adds no Lean kernel declarations or official acceptance claim.

## Sources and attribution boundary

* Restored prior note: `research_resume_20261201/source/erdos1052_mixed_ray_proof.md`, especially Sections 3–5. Public reference named there: https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-single-ray-irrationality-20261130/diagnostics/ERDOS1052_SINGLE_RAY_IRRATIONALITY_20261130.md . The present note does not claim to have fetched that URL again.
* Original unchanged H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean .
* The steps added to the restored argument are the T-free predecessor formula (2), the denominator normalization, and the observation that hypothetical rationality already bounds every multiplier by 2D. The last observation was supplied by the independent task1 audit. No claim of novelty relative to the full published literature is made. The telescoping prime-ray identity and periodic-affine contradiction are inherited from the restored note, with their elementary arguments included here for a self-contained proof.
