# Rank-deficit one: a circuit construction for rectangular tensor formats

Research result in ordinary mathematics, not an official submission or Lean-accepted theorem. Date 2026-11-29. Upstream main inspected at 61f56beb2cbe4a3b5c8e22f886c1917dd1431880; fork main at 2c51b93c40315f0d44015065a3363a1ce9b3503f. Both CONTRIBUTING_AGENTS.md files were read. This branch extends research/friedland-rectangular-grid-extremes-20261129. The original private definitions are unchanged.

## Theorem

Let 2 <= p <= q, a=p+1, b=q+1, R=p*q, s=p+q, and L=p+min(q,p+1)-1. For every positive integer c such that

    c <= R - ceil(R/L),

there exists an R-term complex tangent-spanning configuration for a x b x c (the exact Spans equation from SixSliceTensor). In particular, whenever b<c, c<R and

    (R-1)*(s+c) < (R+s+1)*c <= R*(s+c),

the generic rank is exactly R, the critical ceiling. This is a rank-deficit-one result, not merely the boundary rank R+1 or a rank plateau at R+1.

## Proof

Work in M = C^(p+1) x C^(q+1) (the space of matrices). Use the R pairs labelled (i,j), 1<=i<=p, 1<=j<=q. Write

    x_ij = e_i + alpha_ij e_0,
    y_ij = e_j + beta_ij e_0,
    alpha_ij = t_j^i, beta_ij = u_i^j,

where all t_j are distinct positive integers, and all u_i are distinct positive integers. Then the alpha values are distinct along any row, and beta values along any column. The rank-one matrices x_ij y_ij^T are linearly independent because their interior p x q block consists of the standard basis matrices. Let S be their span and Q=M/S; dim Q=s+1.

Identify Q with the residual border coordinates of a matrix A:

    Q00 = A00 - sum_ij alpha_ij beta_ij Aij
    Q0k = A0k - sum_i alpha_ik Aik
    Ql0 = Al0 - sum_j beta_lj Alj.

These are onto (take A supported on the border) with kernel exactly S. The quotient tangent image H_ij of variations of x_ij and y_ij is the hyperplane with normal in these residual coordinates

    N_ij = (1, -beta_i1,...,-beta_iq, -alpha_1j,...,-alpha_pj).

Verification by explicit solution: for derivative u y_ij^T the only possibly nonzero top residual coordinate is Q0j=u0-sum_l alpha_lj u_l; all left residual coordinates are Ql0=(beta_ij-beta_lj)u_l. Also Q00=beta_ij Q0j + sum_l alpha_lj Ql0. For derivative x_ij v^T the top residual coordinates are Q0k=(alpha_ij-alpha_ik)v_k, the only possibly nonzero left residual coordinate is Qi0=v0-sum_k beta_ik v_k, and Q00=alpha_ij Qi0 + sum_k beta_ik Q0k. Thus the sum is in ker N_ij. Conversely, prescribe arbitrary top and left residual coordinates satisfying the normal equation for Q00. For l!=i choose u_l=Ql0/(beta_ij-beta_lj), and for k!=j choose v_k=Q0k/(alpha_ij-alpha_ik). Set u_i=v_j=0; choose u0,v0 to give Q0j,Qi0. All prescribed coordinates are now obtained, including Q00 by the normal equation. This proves equality with the hyperplane, not just containment.

Let m=min(q,p+1). The L normal vectors indexed by

    (1,j) for 1<=j<=m,
    (i,1) for 2<=i<=p

are independent: the p beta row vectors are affinely independent by the Vandermonde determinant on u_i with powers 0,...,p-1 (q>=p-1). The m alpha column vectors are affinely independent by the Vandermonde determinant on t_j with powers 0,...,m-1 (p>=m-1). In a dependence among the listed normals, the leading 1 coordinate implies the sum of the coefficients is zero. Looking at the beta coordinates then forces the coefficient of each (i,1), i>=2, to vanish and the sum of coefficients of the (1,j) terms to vanish. The alpha coordinates force every remaining coefficient to vanish. Any subset of these normals is independent.

Partition the R term labels into g=R-c nonempty groups of sizes n_h at most L. This is possible since g<=R and g>=ceil(R/L). Allocate a disjoint third-axis block of dimension n_h-1 to each group; their dimensions sum to c. In a group with n_h>=2 choose third factors e_1,...,e_(n_h-1), and for its last point choose their sum. If n_h=1, its third factor is zero (no allocated slice). Fix this pattern once for all groups.

For a single group with n=n_h>=2, permute the labels of the R grid pairs so its n selected normals are independent (choose a subset of the star above). In this specialization, the normal evaluations Q -> C^n are jointly surjective. For arbitrary target slices T_1,...,T_(n-1) in Q choose g0 in Q satisfying

    N_n(g0)=0,  N_j(g0)=N_j(T_j) for j<n.

Then g0 is in H_n and T_j-g0 is in H_j. Use tangent variations of the first two factors of the last point to supply g0 across all n-1 slices, and those of point j to supply T_j-g0 only in slice j. These choices exist by the explicit hyperplane computation. Finally independent third-factor variations of all R terms supply S in every slice, so the actual, unquotiented tangent map on this third-axis block is onto. For a singleton group there is no target block. No assumption of a common grid permutation across different groups is made.

For each group the actual block tangent matrix (using all R independent third-factor variations in its own block and only first/second-factor variations of its own group) has polynomial entries in the common x,y factor parameters. Each group separately has a full-row-rank specialization by the preceding proof. Choose a nonzero maximal minor for each group. The product is a nonzero polynomial over C, hence has a nonvanishing specialization. This is precisely the argument of upstream private SixSliceTensor.Growth.simultaneous_surjectivity. At the common specialization, every block is onto. Variations assigned to different blocks do not interfere because third factors are supported in their own blocks and the third-factor variations have disjoint target coordinates. Combining block solutions gives the exact full Spans a b c R equation.

Finally ab=R+s+1 and a+b+c-2=s+c. If the strict/weak inequalities in the theorem hold, ceil(ab*c/(s+c))=R. The standard parameter-count lower bound and full tangent upper bound therefore yield equality. For formalization, the endpoint after deriving the literal upstream Spans is CriticalReduction.bounded_of_witness (then R1.generic_of_bounded), not a replacement definition of IsGenericRank.

## A whole infinite rank-deficit-one band

For c satisfying the critical ceiling R, the largest possible c is floor(R*s/(s+1))=R-ceil(R/(s+1)). In the cases q=p or q=p+1, L=s-1. For odd p, ceil(R/(s-1))=ceil(R/(s+1)): if p=2h+1, both equal h+1 in both cases. For even p=2h, the two ceilings are h+1 and h, respectively. These claims follow directly by multiplying the denominators by h and h+1. Consequently for even a>=4, b=a or a+1, EVERY admissible strict rectangular c with critical ceiling R is covered. For odd a with b=a or a+1, only the largest c of this rank band is potentially missed by the present construction (other admissible c in the band are covered). More generally any a<=b is covered if the displayed bound on c holds. This does not prove deficit k>=2, nor the possible missed rank-R endpoints for other shapes.

## Reproducibility and scope

The independent diagnostic verify_deficit_one_circuit.py actually constructs the original rank-one factor derivatives, projects via the residual map, and checks the claimed normal annihilations, individual hyperplane rank, independence of the star normals, and full group tangent rank modulo the prime 10007. All 12 selected (p,q) cases passed, and 1998 arithmetic comparisons (p=2..1000, q=p,p+1) passed. The test at modulus 101 encountered a power collision, so it was not treated as a failure of the characteristic-zero theorem; the successful recorded run is at modulus 10007. These finite checks are not the proof of the infinite family.

DeficitOneCircuit.lean contains four Lean candidates for the abstract primal/dual circuit gluing and the cross-coordinate identities. The full finite-dimensional normal-coordinate, Vandermonde, group-partition, and exact parent Spans bridges are not yet formalized. Lean is not installed in the current environment, and the fork's newly added workflows have recently produced no runs; no kernel acceptance is claimed for this branch. Do not submit this multi-file research branch upstream. No original hypothesis is weakened, and no complete Friedland solution is claimed.

Sources:
- https://github.com/lefttosolve2/open-math-agents/blob/61f56beb2cbe4a3b5c8e22f886c1917dd1431880/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean (literal Spans, simultaneous_surjectivity, and H2)
- https://github.com/lefttosolve2/open-math-agents/blob/61f56beb2cbe4a3b5c8e22f886c1917dd1431880/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean (bounded_of_witness and generic rank bridge)
- https://arxiv.org/abs/0805.3777 (original paper)
