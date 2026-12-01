# Rank R-1 band for square first two axes: a Vandermonde circuit construction

2026-11-30. Research only; no new Lean acceptance. Reviewed upstream main 084c4caeee3db50c7292a3833334f939c58e6efb, fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f, both CONTRIBUTING_AGENTS.md, prior deficit-one handoff, related open PRs and Actions. The exact target Spans is the private definition in reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean; no modifications to it. The public bridge is CriticalReduction.bounded_of_witness in the R1 reduction.

## Statement

For 4 <= a <= b, set R=(a-1)(b-1) and r=R-1=ab-a-b. For every positive c <= r-ceil(r/a) there exists an exact complex tangent-spanning configuration with r summands. Consequently the expected generic rank is attained whenever also ceil(abc/(a+b+c-2))=r and the original hypotheses hold.

For a=b, the upper limit equals floor(r*(a+b-2)/(a+b)) = (a-1)(a-2). This is the entire band of expected rank R-1, i.e. one fewer summand than the previous R band. For b>a it is only a sufficient upper-width bound, not the entire band in general.

## Local circuit with n special points (3 <= n <= min(a,b))

Take n special rank-one matrices e_i tensor e_i, i=1,...,n. Their third factors are z_1,...,z_n in C^(n-1), the first n-1 the standard basis, the last minus their sum. The remaining r-n terms have third factor zero in this local problem; all r third-factor variations remain available. The target is the full a*b*(n-1)-dimensional tensor space. We construct the other r-n rank-one matrices.

Partition the first two axes into n selected coordinates and their complements. In the outside/outside block use all coordinate rank-one matrices, (a-n)(b-n) points. For each outside row, use n-1 rank-one matrices supported on the selected columns whose vectors span the sum-zero hyperplane in C^n. The quotient of that block by the third variations of these matrices is one copy of C^(n-1) (apply the sum of the n coordinates). The second-factor/first-factor variations of the special points give the directions z_i there, spanning this quotient. Use the transposed construction for each outside column. This costs (a+b-2n)(n-1) points. The variations used for one such row or column are independent of other rows/columns and of the internal block.

Inside the n*n block, the diagonal entries are filled by third variations of the n special points. The off-diagonal entry (i,j) has the two available third-direction lines z_i and z_j from the special point variations. The remaining n(n-3) rank-one matrices, all supported inside the block, will fill the quotient. The total point count is exactly
n + (a-n)(b-n) + (a+b-2n)(n-1) + n(n-3) = ab-a-b = r.
For n=2, use just two special points and all coordinate rank-one matrices on the outside/outside block, padding to r with zero factors. Their tangent rows/columns and the outside block already fill one slice; 2+(a-2)(b-2)<=r for a+b>=6. A singleton group has no slices.

## Internal off-diagonal circuit

Choose nonzero numbers u_i,v_i such that lambda_ij=u_i*v_j (i!=j) are pairwise distinct. Let N=n(n-1), L=n(n-3)=N-2n. For l=0,...,L-1 choose rank-one point with x_i=u_i^l, y_j=v_j^l. Suppose a dual tensor annihilates all local columns. For each off-diagonal cell (i,j) write w_ij,k for its dual third-coordinate functional evaluated at z_k. Then sum_k w_ij,k=0 and w_ij,i=w_ij,j=0. The diagonal functionals vanish. The third variations of the L extra points imply
sum_{i!=j} lambda_ij^l w_ij,k=0 for every l<L and k.

Let D(X)=product_{i!=j}(X-lambda_ij). The kernel of the L by N Vandermonde moment matrix consists exactly of vectors (P(lambda_ij)/D'(lambda_ij)) with deg P<2n. Indeed Lagrange interpolation gives sum lambda^l P(lambda)/D'(lambda)=0 when deg(X^l P)<=N-2 by comparing the coefficient of X^(N-1). The evaluation map is injective and the moment matrix has rank L, proving equality of dimensions. For each k obtain a unique P_k of degree<2n. The zeros w_ij,i=w_ij,j=0 imply P_k is divisible by
Q_k(X)=product_{j!=k}(X-u_k v_j) product_{i!=k}(X-u_i v_k),
so P_k=(A_k+B_k X)Q_k. Also sum_k w_ij,k=0 implies sum_k P_k=0, by injectivity. It therefore suffices to prove the 2n polynomials Q_k,X Q_k linearly independent for a choice of u,v.

## Nonzero determinant for every n>=3

Take distinct positive real v_1<...<v_n and u_k=1+w_k epsilon+k epsilon^2. Set F(X)=product_j(X-v_j). At epsilon=0,
Q_k=F(X)(X-v_k)^(n-2).
For the polynomial H=sum_k(A_k+B_k X)Q_k, use as coordinates the quotient of H on division by F (a polynomial of degree at most n-1) and the n values H(v_j)/epsilon. The latter are regular at zero, since every Q_k(v_j) vanishes at zero. At zero the quotient is sum Pbar_k, where Pbar_k=(A_k+B_k X)(X-v_k)^(n-2). Differentiating the product Q_k at v_j gives for j!=k
dQ_k(v_j)/d epsilon = -w_k v_j F'(v_j)(v_j-v_k)^(n-2).
For j=k the derivative is zero because there are n-1>=2 vanishing factors. Thus after dividing the j-th evaluation by the nonzero scalar -v_j F'(v_j), the second coordinate block is the evaluation at v_j of sum w_k Pbar_k. Since both polynomials have degree <= n-1, these coordinates vanish precisely when
sum Pbar_k=0 and sum w_k Pbar_k=0.

Let V be the degree<=n-1 polynomial space and V_k=span{(X-v_k)^(n-1),(X-v_k)^(n-2)}. There is a nondegenerate duality V* -> degree<=n-1 polynomials in t, given by L -> L((X-t)^(n-1)); this is an isomorphism because all binomial coefficients are nonzero in C. Under it, L annihilates V_k iff its polynomial has a double zero at v_k. Thus any m distinct V_k have direct sum of dimension 2m if 2m<=n: their annihilator dimension is n-2m, by divisibility by the product of the squared linear factors.

If n=2m, assign w=0 to m indices and w=1 to the other m. The two equations force each group sum zero, then all components vanish by this directness.

If n=2m+1, assign w=0 to the m smallest v, w=1 to the m largest, and w=2 to the single middle v_*. Denote the sums of the two groups by A,B and middle component by C. The equations A+B+C=0 and B+2C=0 imply A=C and B=-2C. Thus C belongs to both codimension-one group spans and V_*. Their annihilating functionals correspond under the duality to f_A(t)=product_{i in A}(t-v_i)^2 and f_B(t)=product_{i in B}(t-v_i)^2. On the basis (X-v_*)^(n-1),(X-v_*)^(n-2) of V_*, the evaluations of the two functionals are (f_A(v_*),-f_A'(v_*)/(n-1)) and the corresponding pair for f_B. Both values f_A(v_*),f_B(v_*) are nonzero. The logarithmic derivatives f_A'/f_A=2 sum_{i in A}1/(v_*-v_i) and f_B'/f_B have opposite signs. Therefore these two restrictions are independent and C=0. Directness in each group gives all components zero.

The limiting 2n by 2n coordinate map is therefore injective, hence invertible. Its determinant is a polynomial in epsilon after the stated divisions (each numerator has zero constant term). For sufficiently small nonzero rational epsilon it is nonzero, so the original 2n polynomials are independent: if H=0 then these transformed coordinates vanish. For small positive epsilon the u_i are distinct because of their distinct quadratic coefficients even within equal-weight groups. Products with different v_j stay distinct by continuity, and products with equal v_j are distinct because u_i are distinct. This satisfies the Vandermonde assumption. All dual entries vanish, proving exact local surjectivity in characteristic zero. No assumption on n being prime or on a finite field.

## Global gluing and expected rank

Given c<=r-ceil(r/a), partition r labels into r-c nonempty groups, each of size <=a (possible because r<=a*(r-c) and r-c<=r). Give a size-n group its n-1 exclusive third coordinates and the above circuit factors there; all other groups' z factors vanish on those coordinates. For each group separately the exact local tangent matrix in the shared first/second factor variables has a nonzero maximal minor by the local construction (permute labels as needed). The product of the finitely many nonzero minor polynomials is nonzero over C, giving one simultaneous configuration. This does not assume separately chosen x,y agree. All x/y variation columns for a term affect only its own group; all z variations independently address each third coordinate. Thus the full tangent map is surjective. This is the mechanism of the parent's Growth.simultaneous_surjectivity.

For a=b, ab-r=2a, a+b-2=2a-2, and c<=r-ceil(r/a) iff ab*c<=r*(a+b+c-2). Consequently every expected-rank-r format in the original domain with equal first two dimensions is covered. Apply the parameter-count lower bound to obtain equality, or the existing bounded_of_witness and generic_of_bounded lemmas once the exact Spans is formally established. This proof does not cover smaller rank bands or all rectangular formats.

## Actual verification

The accompanying JS script uses exact integer modular arithmetic in GF(10007) (all intermediate integers far below 2^53). It checks polynomial coefficient matrix rank 2n for n=3..16, constructs the original local tangent matrices with the explicit rank-one factors in ten formats, and verifies all local sectors at one common factor configuration in seven formats. All passed; see deficit_two_vandermonde_results.txt. These finite checks are independent of the infinite-parameter proof. No new Lean theorem is claimed accepted. Remaining formal obligations: polynomial interpolation identity, confluent duality, determinant specialization, local matrix/coordinate matching, and private-scope gluing. Do not submit as an official proof until the exact target and standard axioms pass the checker.
