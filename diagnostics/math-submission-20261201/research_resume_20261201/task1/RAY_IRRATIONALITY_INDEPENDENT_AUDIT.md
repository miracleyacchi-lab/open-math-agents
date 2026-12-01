# Independent mathematical audit of the unrestricted prime-ray theorem

Date: 2026-12-01. Auditor: task1. This is a paper-proof and scope audit, not a
Lean build or an independent rerun of the finite computation.

Audited source:
`../task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md`

Audited SHA256:
`e3b07460be2a4507018d6edce7175251cb8c1e20522be035154a2b9ed058451a`

## Verdict

Theorem 1, Corollaries 2–5, and the finite-block lemma are mathematically
accepted as written. No correction is required. Their conclusions are not
being identified with a proof of the original H2 or of bounded L => bounded K.

## Checks

1. **No multiplier restriction remains.** If the normalized limit is C/D,
   the positive integer remainders r_i=Dp_i-CA_i lie in [1,D]. Thus
   m_(i+1)=(r_(i+1)+D)/r_i<=2D. This supplies the fixed finite set of multiplier
   primes; it is not an added hypothesis. Increasing prime labels eventually
   lie outside that finite set. This strengthening was supplied by task1.

2. **The denominator normalization is exact.** For T the primes appearing
   infinitely often in the multipliers, divide D and r_i by the T-part G of D.
   The explicit requirement v_s(A_i)>=v_s(D)+1 ensures that A_i/G vanishes
   modulo every s in T, while (D/G)p_i does not. Hence the normalized states
   are T-free integers in [1,D/G]. All primes that appear only finitely often
   have already been removed from the subsequent multipliers.

3. **Reverse uniqueness is sufficient.** From w+D'=mz, with z T-free and m
   T-smooth, m is exactly the T-part of w+D'. Every state has at most one
   incoming edge. The set of infinitely visited states is finite, and its
   predecessor function is onto and therefore bijective. Thus the actual
   multiplier path is eventually periodic. This is not an assertion that
   arbitrary finite-state forward branching is deterministic.

4. **The periodicity contradiction uses actual primality.** A multiplier
   period gives an affine permutation modulo the prime at its start. The
   orbit of zero returns to zero. The corresponding later integer is strictly
   larger than that starting prime and divisible by it, contradicting its
   primality. Invertibility follows from the prime being outside T.

5. **Deleting a finite initial segment is handled correctly.** The normalized
   limit of the restarted ray is A_N q; its Euler product is the stated
   nonzero rational numerator divided by A_N q. Hence a finite nonzero
   rational factor cannot turn the irrational ray product into a rational
   product. The proof does not use this assertion for two irrational factors.

6. **Finite leaves imply the stated component structure.** Every vertex has
   a leaf descendant because labels strictly decrease. Each connected
   component is covered by the upward parent paths of its finitely many
   leaves. These paths merge in a connected forest with unique parents.
   Thus an infinite component is a single ray after finitely many vertices.
   A rooted component is finite because all its labels are bounded by its
   root. This validates Corollary 4.

7. **The E_off compactness argument retains mass and a chain.** The reciprocal
   tail is at most (B+2)/H. This gives uniform convergence of prefix products
   and F(S)=R. Intersecting a full chain with a numerical prefix keeps every
   intermediate vertex. The second membership diagonal therefore produces
   one infinite parent chain omitting at most B limit vertices. Filling its
   intermediate vertices only decreases the omitted count.

8. **The finite-support exclusions are arithmetic, not circular.** At fixed e,
   the limit target has 2-adic valuation zero, whereas every nonempty finite
   ordinary support product has positive 2-adic valuation. For target 2, the
   largest prime of a nonempty finite support cannot cancel from the product
   denominator. At fixed a, the exact 2-budget bounds the support cardinality;
   the finite limit has 2-adic valuation at most a while the target has a+1.
   Consequently the bound on e does not assume the earlier bounded-(L,K)
   theorem.

9. **The finite-block estimate is safe.** A path in an incoming-degree-one
   graph cannot enter a cycle from outside. If it repeats, it starts on a
   cycle; the affine permutation modulo p_0 bounds the number of repetitions.
   The displayed n<D(p_0+1) is a valid upper bound. Its bounded T-free state
   hypothesis is explicit; the note does not claim it is automatic for every
   finite forest or uniform in E_off.

10. **Notation and scope are accurate.** E_off is the number of vertices
    outside a longest chain, distinct from the main research K (nonleaf
    vertices with M!=2) and L (total leaves). The conclusions cover both
    exponent parities when no odd-e restriction is stated. The odd-e leaf-3
    assertion is separately identified. No fixed-group ESS theorem or Lean
    formalization is used in this new proof.

## Residual limitation

Two or more independent growing rays remain. Their normalized limits may be
individually irrational without their product being irrational. The new theorem
forces E_off to diverge along unbounded-a actual sequences, but does not force
the total leaf count to diverge. The original H2 remains open.

## Ledger provenance

Before freezing this audit, the restored latest shared ledger
`../source/ERDOS1052_SHARED_LEDGER_20261201.md` was checked, including M22–26
and Section 17. Its SHA256 is
`209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`.
M25–26 do not already assert the unrestricted rational-limit obstruction;
their selected-exponent congruence graph arguments are distinct. The earlier
mixed-ray note only certified denominators through 2000. The present result
removes that restriction by a general proof. This comparison is to the
restored research record, not a literature priority claim. Section 17 records
an uncreated upstream PR and incomplete full-file checker, neither of which
is described here as an accepted reduction.
