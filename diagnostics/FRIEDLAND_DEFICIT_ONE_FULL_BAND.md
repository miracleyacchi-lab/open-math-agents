# Full rank-deficit-one band for a,b >= 4 (research, not Lean accepted)

2026-11-30. Upstream main c5d56477a233407015cdbd32b7bfff3092174409; fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f. Both CONTRIBUTING_AGENTS.md read. Extends the preceding deficit-one circuit construction, not a submission. The exact parent Spans is in reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean.

## Claim
For p=a-1 >=3, q=b-1 >=p, R=pq, s=p+q, the exact complex tangent-spanning configuration Spans a b c R exists for every positive c <= R-ceil(R/(s+1)). In particular it proves the expected generic rank on the entire rank-R band, wherever ceil(ab*c/(s+c))=R (and the original dimensional hypotheses hold). No claim for rank <= R-1.

## Normal perturbation
Use the previous branch's grid x_ij=e_i+alpha_ij e_0, y_ij=e_j+beta_ij e_0, 1<=i<=p,1<=j<=q. S is the span of the R rank-one matrices. Each tangent image in Q=M/S is a hyperplane; its annihilator B_ij, viewed as a bilinear form in S^perp, is normalized by B_ij(0,0)=1. The border coordinates of B_ij are
(1,-beta_i1,...,-beta_iq,-alpha_1j,...,-alpha_pj).
Interior entries are determined by evaluating at the grid points:
B_ij(l,k)=alpha_lk beta_ik + beta_lk alpha_lj - alpha_lk beta_lk.
The restriction S^perp -> border coordinates is an isomorphism since the interior rank-one coordinate matrix is the identity.

Perturb selected x factors by epsilon e_l, or y factors by its transposed version. The same normalized normals exist as rational functions regular at epsilon=0: solve the square system of R-1 other rank-one constraints, a+b-1 independent tangent constraints at the selected point, and B00=1. The coefficient matrix is invertible at zero by the prior hyperplane result; the tangent basis may use all x variations and all y variations except e_0 since y_0!=0. Its determinant remains a nonzero rational function. Border restriction on S^perp remains an isomorphism near zero since the R interior rows remain independent.

For a single x perturbation at (s,t) toward e_l, l!=s, differentiate the constraints for B_ij at any OTHER point (i,j). Write D=B_ij(e_l,y_st). The first derivative has B'00=0 and interior entries
B'_{uv}=-alpha_uv B'_{0v}-beta_uv B'_{u0}-[u=s,v=t] D.
The tangent equations then show:
* if i=s, j!=t, the only nonzero possible border derivative is B'0t=D/(alpha_sj-alpha_st), where D=(alpha_lt-alpha_lj)(beta_st-beta_lt);
* if j=t, i!=s, the only nonzero possible border derivative is B's0=D/(beta_it-beta_st)=alpha_lt, independent of i;
* otherwise all border derivatives vanish.
These follow directly by inserting the interior equation in x_ij^T B'=0 and B' y_ij=0. Derivatives from simultaneous perturbations add. For y perturbations interchange the axes.

For a rectangle combination N_(s,j0)-N_(s,j)-N_(r,j0)+N_(r,j), its border vector is zero at the grid. When r is an unperturbed reference row, and both control columns j0,j avoid the columns perturbed in row s, the derivative from each x perturbation in another row cancels: if its column equals a control, the two affected derivatives are equal by the second formula, and otherwise both are zero. Perturbations in row s at column t therefore contribute only to coordinate 0t, with value
F(t,j0)-F(t,j), F(t,j)=(alpha_lt-alpha_lj)(beta_st-beta_lt)/(alpha_sj-alpha_st).

## Rectangular case q>=p+1
Choose beta_ij=u_i^j for distinct positive u_i. The beta row differences project injectively to their first p-1 coordinates (Vandermonde), and each column has distinct entries. Choose alpha algebraically generic; each row has distinct entries and the q alpha columns affinely span C^p. These conditions are nonzero polynomial conditions. The original border span W has dimension 2p: one leading-coordinate vector, p-1 independent top differences, p independent left differences. The top coordinate vectors e_t with t=p,...,q give a basis of the quotient by W.

Partition these q-p+1 free columns into two sets T_1,T_2 of sizes differing by at most 1, assigned to rows 1,2; reference row r=p. Each size n_s satisfies 2*n_s <= q-1 because p>=3. Thus select distinct controls j0,j_1,...,j_n_s outside T_s. Pair each t_h in T_s with j_h. Perturb x_(s,t) toward e_p for t in T_s. No rectangle includes a perturbed point in its own row, and no point in the reference row is perturbed. Rectangles may use controls perturbed in the OTHER row, whose derivative contributions cancel as above.

For row s, its n_s rectangle derivatives in the coordinates T_s form a square matrix with entry F(t_h,j0)-F(t_h,j_i). This matrix is generically invertible: multiply its h-th column by (alpha_s,j_h-alpha_s,t_h), and then specialize alpha_s,t_h=alpha_s,j_h. All off-diagonal entries become zero; the diagonal becomes
-(alpha_p,t_h-alpha_p,j_h)(beta_s,t_h-beta_p,t_h),
nonzero. The remaining denominators are nonzero because the controls are distinct and outside T_s. This proves nonvanishing of the rational determinant, not a claim that the original grid should be evaluated at a collision. The two determinants, alpha affine-span condition, and row-distinctness conditions simultaneously hold on a nonempty Zariski-open set. The two rectangle derivative blocks thus span all free top directions modulo W.

## Square q=p
For p>=4 use alpha_ij=t_j^i and beta_ij=u_i^j with distinct positive parameters. W has dimension 2p-1, missing the last top and last left directions: the truncated Vandermonde matrices on the first p-1 coordinates show these two directions are independent modulo W.
Perturb x_(1,p) toward e_2 and y_(p,1) toward e_2. Use rectangles (1,2),(1,3),(2,2),(2,3) and (2,1),(3,1),(2,2),(3,2). The first avoids the second perturbation's row and column, the second avoids the first perturbation's row and column. Their first derivatives are multiples of the last top and last left directions, respectively. They are nonzero: the ratios (t_p^2-t_j^2)/(t_j-t_p)=-(t_p+t_j) for j=2,3 differ; the transposed ratio with u does also. For p=q=3 use the previous star bound: L=5, R=9, cmax=7, so its c bound equals the desired bound.

## From derivatives to rank
Take a basis of W from the grid normals and add the indicated rectangle combinations divided by epsilon. These rational border rows are regular at zero, with the derivative rows as their values there. At zero their determinant in the (s+1)-dimensional border space is nonzero. Hence the determinant is a nonzero rational function of epsilon. Choose complex epsilon avoiding its zeros and poles, as well as the finitely many exclusions for the normal systems and the interior restriction. For epsilon!=0 all added rows lie in the span of the actual normals. Consequently those normals span the full Q^*, so s+1 independent normals occur. This is an existence argument in characteristic zero, not a numerical approximation.

## Exact tangent gluing
For any 1<=c<=R-ceil(R/(s+1)), partition the R term labels into R-c nonempty groups each of size <=s+1. Allocate n-1 third-axis coordinates to a group of size n, with third factors e_1,...,e_(n-1), sum e_i; a singleton contributes no coordinates. For each group separately permute the labels so its normals are independent. The prior circuit proof applies unchanged: choose a common g in the last hyperplane with its evaluations on the other normals equal to the target evaluations, subtract g from each target slice, then use the first/second variations and all R third variations to fill the unquotiented target. Group-specific permutations are NOT asserted to be simultaneous. Instead each local actual tangent matrix has a nonzero maximal minor polynomial in the shared factors. Their product is nonzero over C, so one common configuration works for every group; disjoint third supports permit gluing. This is exactly the mechanism of upstream Growth.simultaneous_surjectivity.

Since ab=R+s+1, the maximum c with ab*c <= R*(s+c) is floor(R*s/(s+1))=R-ceil(R/(s+1)). Thus this covers every expected-rank-R format for a,b>=4, with the parameter-count lower bound giving equality. The exact parent Spans and bounded_of_witness/generic bridge are still to be formalized; no new Lean acceptance is claimed. Rank below R, general square growth and the full original theorem remain open in this project.

## Verification
The accompanying Python diagnostic independently solves the square normalized normal equations and their differentiated equations over GF(10007), checks the original grid rank, rectangle derivative supports and full augmented rank, and evaluates the actual perturbed normals until full rank is obtained. Local run: 20/20 cases passed, including p=3,q=20; p=4,q=4; p=6,q=6. This is verification of the construction, not proof of the infinite quantifier. See DeficitOnePerturbation.lean for unverified algebraic components.
