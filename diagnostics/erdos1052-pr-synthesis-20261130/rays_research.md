# Smooth-ray audit and rational isolation theorem

2026-11-30. Independent research note for the ongoing Erdős 1052 H2 investigation.
This is a mathematical proof audit and extension, not a Lean kernel acceptance.
The exact H2 remains unresolved.

The complete earlier irrationality proof is included in [background/erdos1052_general_ray_proof.md](background/erdos1052_general_ray_proof.md).

## 1. Audit of the previous smooth-ray lemma

I checked the proof in `prior/erdos1052_general_ray_research/erdos1052_general_ray_proof.md`.
The argument appears sound, with the following essential hypotheses retained:

* A is a fixed finite set of primes.
* The vertices p_i are primes outside A and form a strictly increasing sequence.
* p_(i+1)+1=m_(i+1)p_i, where m_(i+1)>=2 is A-smooth.

The normalized limit q=lim p_i/M_i is positive, and the ray product is (p_0+1)/q.
Assuming q=U/V rational, discarding finitely many terms makes every remaining
multiplier prime occur infinitely often. Removing the corresponding smooth part
g of V gives integer states z_i=(Vp_i-UM_i)/g in [1,D], D=V/g, coprime to the
active multiplier primes. The identity z_(i+1)+D=m_(i+1)z_i uniquely determines
the preceding state and the multiplier from the next state. In a finite directed
graph with indegree at most one, any infinite path is eventually periodic.
Periodic multipliers induce an invertible affine map modulo a vertex prime;
eventual return to zero would make a larger vertex divisible by that prime.
This contradicts primality. The infinite ray product is therefore irrational.

In particular, no restriction on the rational denominator is needed. The
coprimality of the active primes with both D and p_i is precisely what makes
the reverse step valid. The proof does not extend just by taking a product of
two such irrational quantities.

## 2. New extension: an effective rational gap for one smooth ray with exceptions

Fix a finite prime alphabet A and an integer K>=0. Let C(A,K) be the family of
finite sets X of positive integers admitting a subset C={p_0<...<p_r} such that:

1. every p_i is an odd prime outside A;
2. p_(i+1)+1=m_(i+1)p_i with m_(i+1)>=2 A-smooth;
3. |X\C|<=K.

The empty path C is allowed. Elements of X\C need not be prime. Write

    F(X)=prod_(x in X)(1+1/x).

### Theorem 2.1 (one-sided rational isolation)

For every positive rational R there is a computable rational delta>0 such that

    X in C(A,K), F(X)<R  ==>  F(X)<=R-delta.

### Proof

For every integer B>K+2, put t_B=(K+2)/B. Along the chain,

    p_(i+1)-1 >= 2(p_i-1).

Consequently the reciprocal sum of path vertices exceeding B is at most 2/B,
and the at most K other elements contribute at most K/B. Thus, uniformly in X,

    sum_(x in X,x>B)1/x <= t_B,
    F(X intersect [1,B]) <= F(X)
      <= F(X intersect [1,B])/(1-t_B).                 (1)

Suppose the gap did not exist. Choose X_j in the family with F(X_j)<R and
F(X_j)->R. Mark a witnessing path C_j for each X_j. By diagonal extraction,
membership of every positive integer in X_j and C_j stabilizes. Let S and C
be the two limiting sets. We have |S\C|<=K. Consecutive elements of C satisfy
the same smooth-edge relation: all potential intermediate vertices between
two fixed endpoints lie in a finite interval and have stabilized as well.

The uniform tail (1) gives F(S)=lim F(X_j)=R. If C is finite, S is finite.
Eventually S is contained in X_j, which forces F(X_j)>=F(S)=R, a contradiction.
If C is infinite, its product is irrational by the audited lemma in Section 1.
Multiplication by the rational product of S\C preserves irrationality, again
contradicting F(S)=R. This proves existence of the positive gap.

For effectivity, enumerate all sets S in C(A,K) contained in [1,B], retaining
only F(S)<R. This is a finite, decidable search: enumerate prime paths in the
finite increasing graph and at most K arbitrary integer exceptions. Let U_B
be the largest retained product. For R>1 the empty set ensures this maximum
exists. Increase B until

    U_B < R(1-t_B).                                   (2)

This search terminates. Otherwise there would be retained sets S_B with
R(1-t_B)<=F(S_B)<R at arbitrarily large B. Applying the same diagonal argument
to S_B contradicts the preceding paragraph. Once (2) holds, formula (1) gives

    delta = R-U_B/(1-t_B) > 0.

If R<=1 the assertion is vacuous because F(X)>=1, and any sufficiently small
positive rational delta works. This completes the effective proof. QED.

### Corollary 2.2 (finite exact rational supports, with a computable size cutoff)

For each fixed A,K,R there are only finitely many X in C(A,K) satisfying F(X)=R.
Indeed, remove the largest element M of a nonempty exact support. The resulting
set still belongs to C(A,K): if M is on the path, it is its final vertex, and
otherwise an exception was removed. Therefore

    F(X\{M})=R*M/(M+1) <= R-delta,
    R/(M+1) >= delta,
    M <= R/delta-1.

This bounds every element of every exact support and gives an exhaustive
finite enumeration in principle. This is a computability result, not a useful
running-time guarantee.

## 3. Forest extension: boundedly many vertices off a longest ordinary chain

The same argument covers the graph actually used for H2, rather than only
already smooth edges. Fix a finite alphabet A containing 2. Let P be a finite
set of odd primes outside A with:

* successor closure: every prime outside A dividing p+1 belongs to P;
* ordinary squarefreeness: these prime factors occur only to exponent one;
* unique parents: each ordinary prime divides q+1 for at most one q in P.

Let X be a disjoint union of P and at most J arbitrary positive integer
components. Suppose P has an ascending edge path C, with q|p+1 at each step,
such that |P\C|<=K. Then the conclusions of Section 2 hold with this larger
family, for fixed A,J,K. The uniform reciprocal tail becomes (J+K+2)/B.

To justify the infinite-limit step, successor closure, ordinary squarefreeness,
and unique parents all pass to the limit on every fixed interval. In an infinite
limiting chain, every ordinary child other than the preceding chain vertex is
outside the chain. Only K such vertices exist; each has at most one parent.
After finitely many attachments, the limiting chain therefore satisfies
p_(i+1)+1=m_(i+1)p_i with m_(i+1) A-smooth. Its infinite tail has irrational
product. The finite rest multiplies that product by a positive rational.

Finite prefix families are again effectively enumerable, so the gap is
computable. Removing a largest ordinary vertex preserves successor closure
and the path property; removing a largest exceptional component also preserves
the hypotheses. Thus exact rational supports are finite as before.

### Application to the present H2

Use A={2,5}, J=2, X={2^a,5^e} disjoint-union P, and R=2. The components are
distinct in the H2 range, and the balance is exactly F(X)=2. Consequently:

    For each fixed K, only finitely many (a,e,P) satisfying the balance
    and |P|-longest_chain_length<=K exist.

This directly bounds all components and both exponents, and supplies a
computable finite search in principle. The preceding research already bounded
a for fixed K; this gives a direct rational-gap formulation and a more general
finite-support theorem. It does NOT provide a uniform bound on K in H2.

## 4. A sharper elementary width/depth relation

For a finite downward forest with unique parents, let L be the number of
terminal leaves. Let D be the maximum, over pairs of vertex-disjoint directed
paths, of the smaller vertex count, with D=0 if no pair exists. Let K be the
number of vertices outside a longest directed path. Then

    K <= (L-1)D.                                     (3)

Proof: choose a longest leaf-to-root path C. Each of the other L-1 leaves has
a unique upward path. Its part before first meeting C (or its entire path if
it never meets C) is disjoint from C. This part has length at most D because
C is at least as long. These L-1 pieces cover every vertex outside C. Summing
their lengths proves (3); overlaps only make the bound more generous.

Together with Section 3, bounded L and bounded D imply finiteness of the H2
supports. Conversely, an unbounded-a family must have unbounded leaf count or
arbitrarily long pairs of disjoint paths. This is a structural reduction, not
a proof that either alternative is impossible.

## 5. Why the two-ray case really needs additional prime arithmetic

There is an exact two-ray countermodel after primality is dropped. This is
NOT a counterexample to a prime-ray conjecture or to H2.

Set q_1=sqrt(6) and q_2=16/sqrt(6). Their ceilings are 3 and 7. For each j,
expand p_(j,0)-q_j in binary, and let k_(j,1)<k_(j,2)<... be its positions
with digit one. Put k_(j,0)=0 and

    p_(j,i)=2^k_(j,i) * (p_(j,0)-sum_(h<=i)2^(-k_(j,h))).

These are increasing odd positive integers and satisfy

    p_(j,i)+1=2^(k_(j,i)-k_(j,i-1))*p_(j,i-1).

Their normalized limits are q_1 and q_2. Hence their two infinite ray products
are respectively 4/sqrt(6) and sqrt(6)/2. Each is irrational, but their product
is exactly 2. The rays are disjoint: q_2/q_1=8/3 lies strictly between the
neighboring powers 2 and 4, and for every pair of nonnegative k,l the real
numbers 2^k q_1 and 2^l q_2 differ by more than 1, so their ceilings differ.

First vertices:

* first ray: 3,5,79,157,1255,2509,5017,...;
* second ray: 7,27,53,105,419,837,1673,... .

The composites 1255 and 27 explicitly violate the required prime condition.
Thus geometric growth, disjointness, smooth multipliers, and telescoping alone
cannot prove a multiple-ray irrationality theorem. The prime requirement, or
another genuine arithmetic restriction, has to enter at the multi-ray stage.

## 6. Relation to another research PR

PR https://github.com/lefttosolve2/open-math-agents/pull/107810 contains
`finiteOnePathSupports` and `coverFromStarts` in its proposed Lean file. I read
the diff materialized as `research/pr_review_sources/pr107810.lean`.
Its one-path theorem permits arbitrary positive integer exceptions but uses
pure dyadic edges p_(i+1)+1=2^s_i*p_i. The proposed reduction itself belongs
to the repeated-prime-257 branch, rather than our repeated-prime-5 H2.
The smooth-alphabet extension in Sections 2–3 does not directly follow by
instantiating that dyadic Lean theorem; it uses the earlier general reverse-
uniqueness lemma. No claim of novelty beyond this comparison is made.

The PR is open in the metadata examined by the PR-review agent. A compilation
or kernel-acceptance claim for that PR must be established separately.

## Conclusion

The one-ray proof survives the audit, and its compactness argument yields a
general effective rational-gap/finite-support theorem. The unresolved obstacle
is still a uniform structural restriction excluding unbounded branching or
multiple simultaneously long prime rays. There is no completed proof of H2.
