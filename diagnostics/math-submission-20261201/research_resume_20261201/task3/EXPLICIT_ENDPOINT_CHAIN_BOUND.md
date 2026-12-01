# An explicit finite bound for prime chains with a fixed positive endpoint defect

2026-12-01. Original H2 continuation; paper theorem, no Lean or official-checker acceptance claimed. This note strengthens Section 3 of `../task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md`. Its proof is entirely finite: it uses no limits, compactness, infinite-path principle, or Konig's lemma. The explicit recursion was proposed by the root agent and independently checked here.

## 1. Statement and explicit constants

Fix a prime b and positive integers C,D,E. Consider any finite prime chain

    p_0=b, p_1,...,p_n,
    p_(i+1)=m_(i+1)*p_i-1,       m_(i+1)>=2 integer,
    A_0=1, A_i=product_(j=1)^i m_j,

with positive endpoint defect

    D*p_n-C*A_n=E.                                      (1)

The integers C and D need not be coprime. No smoothness or prior bound on the multiplier prime support is assumed.

Define natural numbers

    H = D+E,
    R = 2D+E,
    W0 = R+D,
    B_0 = max(b,R^2),
    B_(j+1) = B_j * R^[H(B_j+1)+1],      0<=j<=W0.     (2)

Then all prime labels and the edge count obey

    p_i <= B_(W0+1)       for every 0<=i<=n,
    n <= R + sum_(j=0)^W0 [H(B_j+1)+1].                 (3)

All multipliers obey m_i<=R. In particular the height and length bounds in (2)–(3) do not depend on C. They are finite, explicit integer recursions; no giant numerical value is evaluated in this note.

## 2. Every prefix has a bounded positive integer remainder

Put

    r_i=D*p_i-C*A_i.

Then r_n=E and

    r_(i+1)=m_(i+1)*r_i-D.

The exact backward formula is

    r_i = E/(m_(i+1)...m_n)
          + D*sum_(k=i+1)^n 1/(m_(i+1)...m_k).

Every term is positive and every multiplier is at least 2. Thus

    1 <= r_i <= D+E = H.

The lower bound uses integrality. Consequently

    m_(i+1)=(r_(i+1)+D)/r_i <= H+D=R.                  (4)

If n=0 the formulas have the usual empty-product and empty-sum interpretation and remain valid. All later reasoning also permits empty blocks.

## 3. A finite graph block lemma with separate state cap and offset

Let T be any finite prime set, let h>=1 and d>=1, and let

    x_0,...,x_l

be increasing primes outside T satisfying x_(i+1)=u_(i+1)*x_i-1, with T-smooth integer multipliers u_(i+1)>=2. Suppose integers z_0,...,z_l satisfy

    1<=z_i<=h,       z_i is T-free,
    z_(i+1)=u_(i+1)*z_i-d.                             (5)

Here T-free means divisible by no prime in T; the state cap h and offset d are independent parameters. Then

    l < h(x_0+1).                                     (6)

**Proof.** In the finite graph of T-free states in [1,h], an edge z->w satisfies w+d=u*z. The multiplier is exactly the T-smooth part of w+d and z is its T-free part. Every target therefore has at most one predecessor.

A directed cycle cannot be entered from outside, since each cycle vertex already has its unique incoming edge from within the cycle. A path either has no repeated vertex, or begins on a directed cycle, follows that cycle for a while, and may then leave into a path with no repeated vertex. It cannot return to the cycle or enter another one. In the acyclic case l<h.

Otherwise let the initial cycle have length c<=h. Its multiplier word is fixed. Composing that word gives an affine map x->M*x-k with M T-smooth. Because x_0 is a prime outside T, this is a permutation modulo x_0. The orbit of 0 returns to 0 in at most x_0 iterations. Thus the prime path cannot complete x_0 periods: some later label would be divisible by the smaller prime x_0. Fewer than c*x_0 cycle edges are possible, followed by at most h edges after exit. This proves (6). The proof uses only finite pigeonhole and prime divisibility. QED.

If T is empty there are no T-smooth multipliers >=2, so a block has zero edges and (6) is automatic.

## 4. Active primes and a finite budget for bad edges

Let S be the set of primes at most R, containing every multiplier prime factor by (4). At index i define

    T_i = {s in S : v_s(A_i) >= v_s(D)+1}.

An edge from i to i+1 is called bad if its multiplier contains some prime in S minus T_i. Otherwise it is good. The classification uses the active set at the start of the edge.

For each fixed s, every edge containing s while s is inactive raises v_s(A) by at least one, from a starting value zero. There can therefore be at most v_s(D)+1 such edges. Charging a bad edge to any one of its inactive prime factors gives

    number of bad edges
      <= W := sum_(s prime, s<=R) [v_s(D)+1]
       = pi(R)+Omega(D)
      <= R+D = W0.                                    (7)

Here Omega(D) is the total prime-factor multiplicity, with Omega(1)=0. All prime factors of D are at most R, and Omega(D)<=D, so the coarse last bound is valid also for D=1. No assumption on C is used.

The active sets increase monotonically. Along a good edge no inactive prime factor is added to A, so T_(i+1)=T_i. Thus a maximal consecutive block of good edges has a constant active set T.

## 5. The normalized states on a good block

Consider a good block all of whose prime labels exceed R. Its active set T is fixed. Set

    G=product_(s in T) s^v_s(D),       d=D/G,
    z_i=r_i/G.

For s in T, v_s(A_i)>v_s(D), so also v_s(C*A_i)>v_s(D), with no coprimality assumption on C and D. Since p_i>R>=s is prime, v_s(D*p_i)=v_s(D). Therefore

    v_s(r_i)=v_s(D).                                  (8)

It follows that G divides r_i, z_i is a positive integer, and every s in T fails to divide z_i. Also 1<=z_i<=H/G<=H. Dividing the raw recurrence by G gives

    z_(i+1)=m_(i+1)*z_i-d.

The block multipliers are T-smooth, and every block prime is outside T. All hypotheses of Section 3 are now established with state cap h=H and offset d=D/G. If the starting prime of the block is p, its length is strictly less than H(p+1).

This is the key point: the smooth remainder property is derived for the block from prime valuations. It is not assumed as a new condition on the original chain.

## 6. The small-prime prefix and the explicit iteration

The chain is strictly increasing. If it never exceeds R, it has at most R edges and every label is at most R, so (3) holds immediately.

Otherwise let i_* be the first index with p_(i_*)>R. If b>R, then i_*=0 and its prime is b. If b<=R, then i_*<=R, and the preceding prime is at most R. Equation (4) gives

    p_(i_*)=m_(i_*)*p_(i_*-1)-1 <= R^2-1.

In either case

    i_*<=R,       p_(i_*)<=B_0=max(b,R^2).             (9)

Partition the suffix starting at i_* into maximal good blocks separated by bad edges. With s bad edges there are s+1 good blocks, allowing zero-length first or last blocks, and s<=W0 by (7).

Inductively suppose the j-th good block begins at a prime at most B_j. By Section 5 it has fewer than H(B_j+1) edges. Across any edge, p_next<R*p. Hence the block and a possible following bad edge multiply the prime label by less than R^[H(B_j+1)+1]. Formula (2) bounds the next starting prime and all intervening primes by B_(j+1).

For the last block, which need not have a following bad edge, retaining the same extra +1 only enlarges the bound. Thus s+1 iterations suffice; since s<=W0 and the B_j increase, every suffix label is at most B_(W0+1). The initial labels are already at most B_0.

The small-prime prefix has at most R edges. Counting each good block together with one possible subsequent bad edge, and retaining the harmless dummy final edge, yields

    n <= R + sum_(j=0)^s [H(B_j+1)+1]
      <= R + sum_(j=0)^W0 [H(B_j+1)+1].

This proves (3), including every indexing and empty-block case.

## 7. Consequences and exact boundary

For fixed b,D,E, the same explicit bound covers every positive integer C. The endpoint equation forces C<Db because the positive prefix remainder r_0=Db-C is an integer. Thus there are finitely many possible C as well.

All chains can be enumerated within the explicit multiplier and length caps, using an exact primality test. The recursion is enormous, and no practical computational efficiency is claimed. This theorem is stronger than termination obtained from Konig's lemma, since it gives a finite upper bound by direct arithmetic.

The original H2 has not been reduced to bounded b,D,E of this form. In a decomposition with several growing components, clearing the other components can make D or E grow. No assumption here bounds those quantities from leaf count alone. The theorem therefore supplies a new explicit sufficient condition, not a proof of general bounded L implies bounded K.

## Provenance

The earlier endpoint theorem is in `../task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md`, Section 3; its finiteness proof used the new unrestricted prime-ray theorem. The current proof uses only its finite backward remainder identity and the finite inverse-uniqueness block lemma, then adds the active-prime budget and recursion proposed by the root agent.

The shared ledger through Section 17 was read from the exact local snapshot with Git blob `00f00853d74db21eb4651516bdc56d28fea8abb0` and SHA256 `209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`. K20 remains the previously formalized A(L0,K0) theorem; the recursion in this note has different input hypotheses and is not substituted for it. All new results here are paper proofs, with no new formal acceptance claim.
