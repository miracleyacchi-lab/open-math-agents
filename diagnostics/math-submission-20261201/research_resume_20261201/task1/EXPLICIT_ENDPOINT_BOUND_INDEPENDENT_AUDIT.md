# Independent audit of the explicit endpoint-chain bound

2026-12-01. Auditor: task1. This is an independent mathematical and dependency
audit. It is not a Lean build, an official checker acceptance, or an independent
rerun of the separate finite sample computation.

Audited source: `../task3/EXPLICIT_ENDPOINT_CHAIN_BOUND.md`.

Audited SHA256:
`9914dc5af463872fdefac61b2e86fdbcaa2d4e9b3864152fafc8b772c8d0a6a6`.

## Verdict and exact statement

The theorem and its explicit recursion are accepted without corrections.
For any prime b, positive integers C,D,E, and a finite prime chain

    p_0=b,   p_(i+1)=m_(i+1)*p_i-1,   m_(i+1)>=2,
    A_0=1,   A_i=product_(j<=i)m_j,
    D*p_n-C*A_n=E,

define

    H=D+E, R=2D+E, W0=R+D,
    B_0=max(b,R^2),
    B_(j+1)=B_j*R^[H(B_j+1)+1]  for 0<=j<=W0.

Then

    every m_i <= R,
    every p_i <= B_(W0+1),
    n <= R + sum_(j=0)^W0 [H(B_j+1)+1].

The formulas do not depend on C, and C,D need not be coprime.

## Independent checks

1. **Positive bounded remainders are derived, not assumed.** Starting from
   r_n=E>0 and r_i=(r_(i+1)+D)/m_(i+1), every r_i=Dp_i-CA_i is a positive
   integer. The finite backward expansion gives r_i<=D+E. Alternatively,
   downward induction uses (H+D)/2<=H. Thus no infinite geometric series or
   limiting operation is needed for this first step.

2. **The multiplier support is finite for a stated reason.** The recurrence
   yields m_(i+1)=(r_(i+1)+D)/r_i<=2D+E. Therefore every multiplier prime
   lies in the finite set S of primes <=R. No smoothness restriction is being
   introduced as an additional hypothesis on the original chain.

3. **The active-prime condition has the correct strict inequality.** At the
   start of an edge, T_i consists of s with v_s(A_i)>v_s(D). It is harmless
   that this definition omits v_s(C): since C is a positive integer, the
   stronger condition on A_i already implies v_s(CA_i)>v_s(D). It is therefore
   valid uniformly over C, including C sharing factors with D.

4. **The bad-edge budget is finite and not circular.** A prime s can occur
   on at most v_s(D)+1 edges while it is inactive, because each such occurrence
   increases v_s(A) by at least one. An occurrence that jumps across the
   threshold is counted once and cannot be repeated while inactive. Charging
   each bad edge to one of its inactive prime factors gives the sum bound.
   Since D<=R, every prime factor of D lies in S; hence the sum of these
   valuations is Omega(D)<=D and the number of bad edges is <=R+D.

5. **The good-block normalization proves every hypothesis of its graph lemma.**
   Within a good block T is constant, and all its multipliers are T-smooth.
   If p_i>R, then p_i is outside T. For G=product_(s in T)s^v_s(D), the strict
   active condition and primality give v_s(r_i)=v_s(D) for each s in T.
   Consequently r_i/G is an integer, positive, T-free, and at most H. The
   offset is D/G. The proof does not incorrectly equate that offset with the
   state cap H.

6. **The finite block lemma works with separate offset and cap.** For a fixed
   offset d and T-free states z,w in [1,h], w+d=mz uniquely recovers m as the
   T-part of w+d and z as its remaining part. Thus the graph has incoming
   degree at most one. A repeated path starts on a cycle and cannot later
   enter another cycle after leaving it. The cycle multiplier word is fixed.
   Its affine action modulo the starting prime is a permutation, so the zero
   orbit returns within at most that prime many periods. A later larger prime
   cannot be divisible by the starting prime. This proves the stated block
   length <h(p+1), using only finite facts. Empty T and empty blocks are
   correctly handled.

7. **All small prime labels are accounted for.** Before the first p_i>R there
   are at most R edges, since labels increase strictly. If such a label exists,
   it is b when b>R and otherwise at most R^2-1 by the multiplier cap. Thus
   B_0=max(b,R^2) is valid. If no large label exists, the original assertions
   already hold, so no nonexistent block start is used.

8. **The recursion has enough steps and the correct indices.** At most W0
   bad edges separate at most W0+1 good blocks, allowing empty blocks between
   adjacent bad edges. A block starting below B_j has fewer than H(B_j+1)
   edges. Multiplying by R per edge bounds the block and one following bad
   edge by B_(j+1). Keeping a dummy final edge only enlarges the cap. Therefore
   indices j=0,...,W0, ending at B_(W0+1), cover every possible case. The
   displayed edge-count sum and initial +R are consistent with this same
   decomposition.

9. **The proof is wholly finite.** Its dependency chain is: backward integer
   recurrence; bounded multiplier set; prime-valuation budget; finite graph
   inverse uniqueness; finite affine permutation modulo a prime; explicit
   iteration. It does not use the infinite prime-ray theorem, compactness,
   an infinite-path principle, or Konig's lemma. It is therefore a genuine
   explicit strengthening of the earlier endpoint finiteness proof, with no
   circular invocation of that earlier result.

## Scope and provenance

The actual bounded-leaf problem has not supplied uniform bounds on b,D,E for
all its compressed paths. With several growing components, D or E may grow.
Thus this explicit theorem is a sufficient criterion, not a proof of bounded
L implies bounded K, and not a substitute for the already formalized K20
bound A(L0,K0).

The latest shared ledger was checked at exact snapshot SHA256
`209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`,
Git blob `00f00853d74db21eb4651516bdc56d28fea8abb0`. The active-prime recursion
above is not being identified with M22–26's different conditional bounds.
No new Lean declarations or official acceptance are recorded by this audit.
