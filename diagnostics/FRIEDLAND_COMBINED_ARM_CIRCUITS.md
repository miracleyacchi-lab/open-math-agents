# Mixed-arm circuits: arbitrarily high fixed rank deficits on infinite families

2026-11-30. Research only; not a submitted solution. Upstream main 769cb56c446ce9c0f1c8f8c6cb1061ef0c7eb61a and fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f reviewed, including CONTRIBUTING_AGENTS.md, original private SixSliceTensor.Spans, H2, relevant PRs and Actions. Upstream #36794 merged; fork #16 open draft. Runs 46183422419, 46203809329 and 46203442290 success; 46175024089, 46175175316, 46198956995 failure; 46203214970 queued. This note builds on the internal Vandermonde circuit from research/friedland-deficit-two-vandermonde-20261130 (mathematical argument, not kernel-accepted). No change to the official reduction or its hypotheses.

## Statement

Let 4 <= a <= b, k >= 0, r=ab-a-b-k, and N=min(a, floor((a+b+k)/(k+2))). Assume N>=3 and r>0. Then for every 1<=c<=r-ceil(r/N), the exact complex tangent map in SixSliceTensor.Spans a b c r is surjective for some factors. In particular, if N=(a+b+k)/(k+2) is an integer, this is the entire band of predicted rank r: the upper width bound is exactly floor(r*(a+b-2)/(a+b+k)). On the original admissible domain, parameter-count lower bound gives equality of generic rank whenever predicted rank is r. Relative to critical boundary rank (a-1)(b-1)+1 the deficit is k+2. For every fixed k>=1 there are infinitely many square-first-two-axis families a=b=1+(k+2)t, t large enough, with N=1+2t<=a and the entire rank band covered. This is not a proof of the other bands or the full conjecture.

## One saved point in a combined arm block

Let n>=3, h=n-1, E=C^h, V=C^h and z_0,...,z_(n-1) be the standard basis followed by minus their sum. Any n-1 z_i form a basis. In E* let X_0,...,X_(n-1) be coordinate functionals followed by their sum; any n-1 also form a basis. Let J=C^n with standard coordinates, and Y_i in J* be the all-ones functional except with coefficient zero at i. The Y_i form a basis: their matrix is all-ones minus identity, invertible over C (eigenvalues n-1 and -1). Its dual vectors can be scaled by n-1 to obtain f_i = ones-(n-1)e_i, satisfying Y_l(f_i)=(n-1)delta_li.

Consider E tensor J tensor V, with the special tangent directions E tensor e_j tensor z_j for each j. Add third variations of rank-one points e tensor f_i where e runs over a basis of ker X_i. Explicit basis for i<h: all coordinate vectors except e_i. For i=h: e_l-e_(h-1) for l<h-1. The point count is n*(n-2), exactly one fewer than h*(n-1). Their E tensor J span S is the intersection of the kernels of X_i tensor Y_i: write any matrix in the f_i basis, then each coefficient must lie in ker X_i. Consequently S tensor V is precisely the analogous simultaneous kernel in E tensor J tensor V.

For an arbitrary target with columns T_j in E tensor V, let P_i=sum_(j!=i) X_i(T_j) in V. Because {z_j:j!=i} is a basis, choose scalars c_ij with P_i=sum_(j!=i)c_ij z_j. For each j, since {X_i:i!=j} is a basis of E*, choose U_j in E with X_i(U_j)=c_ij for i!=j. Then the residual columns T_j-U_j tensor z_j satisfy sum_(j!=i) X_i(T_j-U_j tensor z_j)=0 for every i, hence belong to S tensor V and are filled by the chosen third variations. This proves arbitrary-dimensional exact surjectivity, not a finite-field heuristic. It also gives a two-stage linear right-inverse construction with integer/rational factors.

## Local tangent matrix with n special terms, n-1 third coordinates

Choose n<=min(a,b), n>=3, and a+b-2n>=k(n-1). As in the predecessor note, special factors x_i=y_i=e_i and z_i as above are used. All other points have z=0 on this local group, but their third variations are available. Split the first two axes into n selected coordinates and their complements.

- The internal n-by-n block is filled by the diagonal special terms, their internal first/second variations, and n(n-3) internal-only rank-one points from the predecessor's Vandermonde argument.
- The outside/outside block is filled by (a-n)(b-n) coordinate points.
- Identify the two arms (outside rows against selected columns, and outside columns against selected rows, transposed) with (C^(a-n) direct sum C^(b-n)) tensor J tensor V. Special first/second variations give the direction E tensor e_j tensor z_j, independently on each outside coordinate.
- Partition the a+b-2n outside coordinates into k groups of n-1 coordinates, and the remainder singleton coordinates. For a group of n-1 use the new arm construction. A rank-one arm point e tensor f_i is realized by global x=(f_i,e_row), y=(f_i,e_col), with the outside vectors extended by zero elsewhere and split according to which outside coordinate came from which arm. Thus its two arms are exactly e_row tensor f_i and f_i tensor e_col. Its internal and outside/outside components can be subtracted by the already surjective disjoint-support systems. Its z factor is zero locally, so no other variations cause leakage. Singleton arms use the predecessor's n-1 points spanning the sum-zero hyperplane; the quotient is filled by the special directions z_j. All special variations used on the arms are distinct from those used in the internal block.

The count is exactly
n + n(n-3) + (a-n)(b-n) + k*n(n-2) + (a+b-2n-k(n-1))*(n-1)
= ab-a-b-k = r.
Therefore all actual local tangent coordinates, not merely a dimension bound, are covered. For n=2 use two diagonal points with z=1,-1 and coordinate points in the outside/outside block, padding to r. This uses 2+(a-2)(b-2)<=r because N>=3 implies 2k<=a+b-6. A singleton has no third coordinates.

## Global gluing and full bands

Partition r labels into r-c nonempty groups of size <=N. This is possible iff r-c<=r and r<=N(r-c); the assumed c bound suffices. Group size n gives n-1 exclusive third coordinates. For each group separately the local polynomial tangent matrix in the common first and second factors has a nonzero full-row minor by the explicit local proof. The product of these nonzero polynomials is nonzero over C, yielding one simultaneous choice of first and second factors (same argument as the parent's Growth.simultaneous_surjectivity). Each point's first/second variations affect only its own third-coordinate group; third variations are independent over all groups. Thus the actual private Spans follows mathematically.

The dimension-count inequality is ab*c<=r*(a+b+c-2), equivalently (a+b+k)c<=r*(a+b-2), or c<=r-ceil(r*(k+2)/(a+b+k)). When N=(a+b+k)/(k+2) exactly, this equals the proven endpoint. Otherwise the sufficient bound may be smaller: the floor and min cannot be silently removed. When a=b=1+(k+2)t, the integer N=1+2t; for fixed k and sufficiently large t the rank band lies above b and below the critical boundary. All these dimensions are within the original H2 when the original ordering/strict inequalities hold. The result still depends on formalizing the predecessor's Vandermonde argument and on connecting the private Spans and CriticalReduction.bounded_of_witness in the official one-file proof.

## Reproducibility and remaining work

verify_combined_arm_circuits.js uses exact GF(10007) integer row elimination, with intermediate integers far below 2^53, for seven arm sizes n=3..9, ten full local systems and seven global shared-factor systems. Results in combined_arm_circuits_results.txt. The finite verification is independent of the infinite-parameter argument, which works over C.

CombinedArmCircuits.lean is a research candidate for the two-stage arm correction (not accepted until pinned Lean checks). It assumes only explicitly stated solvability of the two omitted-index basis maps, which the elementary construction above supplies mathematically; formal basis construction, residual span, global gluing and internal Vandermonde proofs are still required. No new axiom, no sorry, no weakening of official H2, no claim of full solution. Next obstacle: eliminate the rounding gap using groups with multiple third-factor relations, formalize the arm/kernel basis and old polynomial interpolation, then connect to the original private tangent definition.
