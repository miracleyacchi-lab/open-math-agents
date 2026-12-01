# Uniform (k+1)-marked k-plane construction

2026-11-30. Mathematical proof and exact GF(101) audit; Lean candidates are NOT kernel accepted. Upstream main checked at 2458dbedfbc497ee0f33451f319f6fe5a92a03d2; fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f. Both CONTRIBUTING_AGENTS.md files read. Previous four-mark handoff read; its branch has zero Actions runs. R3.H1 PR 110046 and R3.H2.R1 PR 130198 remain open; fork PR 16 remains draft. Use the public R3 lemmas HigherPencil.augmented_span_of_annihilator and CriticalHigher.Blocks.spans_of_blocks, not private definitions.

## Statement

Let k >= 2, m=k+1, a,b >= m and r >= m. If k(ab-r) <= m(a+b-2), the restricted tangent on a x b x k with m fully varying marked points and r-m points varying only the third factor spans. Consequently, if h>=1 and mh<=r, the ordinary tangent on a x b x kh spans with r points. If r is the dimension-count ceiling and the ordered dimensions satisfy the original hypotheses, this gives the original generic-rank equality.

## Perturbation principle

Suppose A(t): U -> Y is a polynomial linear map and L:Y->Z satisfies L A(0)=0. If A(0)u=0 and L A'(0)u=0 imply u=0, then A(t) is injective for some nonzero complex t. Indeed, the stacked map (A(t), L A(t)/t) is polynomial with value (A(0), L A'(0)) at zero. A maximal minor is nonzero there, hence is a nonzero polynomial; choose t nonzero away from its roots. At t!=0 its kernel is exactly that of A(t). This does not assume that expected dimension implies full rank.

## Marked equations

Use z_0,...,z_{k-1} standard basis, z_k=sum of the basis, so any k of these m vectors are independent. Mark x_i=y_i=e_i for 0<=i<m. Write a=m+d,b=m+e. For a tensor H in the dual annihilator, the marked equations imply H_ii=0 at each marked i, H_ij annihilates z_i when i marked and z_j when j marked. Every exterior rank-one sample (x,y) gives the vector equation sum x_i y_j H_ij=0 in C^k. Use d*e exterior/exterior coordinate products first to kill every exterior/exterior vector.

## Inner block

Use indices modulo m. Let S consist of all ordered (i,j) except j=i,i+1,i+2. For every (i,j) in S take sample x=e_i+t e_{j-1}, y=e_j+t e_{i+2}, supported in marked coordinates. There are m(m-3) samples (zero for k=2). Restrict domain to H_ii=0 and H_ij perpendicular to z_i,z_j. At t=0 measurements are H_ij for selected edges, so the kernel is supported on the missing edges (i,i+1) and (i,i+2). Project each vector equation onto z_i and z_j, which vanish identically at t=0 on the restricted domain. On the kernel the derivatives are respectively z_i.H_{j-1,j} and z_j.H_{i,i+2}: the other first-order terms vanish by the marked equations. For a missing edge of type (j-1,j), the first equation ranges over i with (i,j) in S, exactly m-3 distinct indices outside its endpoints; together with its two marked constraints these give k independent z vectors. For a missing edge of type (i,i+2) the second equation does the same, using j with (i,j) in S. Thus the derivative detects the entire kernel. By the perturbation principle the marked square vanishes for suitable t!=0. For k=2 the off-diagonal marked perpendicular spaces already have dimension zero.

## Arms, including mixed orientation

Tag the d+e exterior labels by their axis and partition into groups of k with one possible remainder q<k. After the inner and exterior/exterior entries vanish, a sample whose marked parts on both axes are v, and whose exterior coefficients on the tagged group are p, gives exactly sum_i,l v_i p_l H_{i,l}=0. Here H_{i,l} is the arm with marked index i and exterior label l, on whichever axis l belongs; H_{i,l} annihilates z_i. The product creates only inner and exterior/exterior terms in addition, already zero. Other exterior labels do not contribute.

For a full group q=k, set t_i=i+1 and w_i=(1,t_i,0,...,0) in C^k. Take the k-1 row vectors p_{i,1}=e_1-t_i e_0 and p_{i,l}=p_{i,1}+e_l for 2<=l<k. These form a basis of w_i^perp and p_{i,l}.w_j=t_j-t_i!=0 for j!=i. For each i and 1<=l<k use marked part v=e_i+epsilon e_{i+l mod m} on both axes, and exterior coefficients p_{i,l}. At epsilon=0 the kernel is H_{i,s}=w_i[s] h_i, h_i perpendicular to z_i. Project sample (i,l) onto z_i; the projection vanishes at zero on the whole restricted domain. Its derivative on the kernel is (t_j-t_i) z_i.h_j for j=i+l mod m. For every j the k-1 source indices i=j-l are distinct and different from j, and their z vectors together with z_j are independent. Therefore h_j=0. The perturbation principle applies. The number of samples is m(k-1).

For a remainder group 1<=q<k, use for each i=1,...,k and each label l the marked part e_i+epsilon e_0 on both axes and exterior coefficient e_l. At zero only H_{0,l} can be nonzero. Projecting onto z_i gives at first order z_i.H_{0,l}, killing it because z_1,...,z_k are independent. This uses kq=ceil(m(k-1)q/k) samples. No sample for q=0. Each group can choose its own epsilon.

## Count and connection to R3

Total number of points = m+de+m(m-3)+ceil(m(k-1)(d+e)/k) = ab-floor(m(a+b-2)/k), using m=k+1. The budget condition guarantees this is <=r. Pad extra exterior samples by zero products. The dual annihilator is zero, so HigherPencil.augmented_span_of_annihilator gives exactly the local span.

For h blocks of k slices, distribute mh point labels into h disjoint marked sets of size m. For each block the other r-m labels are exterior, so the local lemma gives its independent specialization. CriticalHigher.Blocks.spans_of_blocks gives common factors and the full tangent. Assign surplus labels arbitrarily to blocks, with their first/second local variations set to zero when using the witness. Reindex Fin h x Fin k by Fin (kh). CriticalLastSlice.TwoPlanes.generic_rank_of_witness (with the rank ceiling and ordered dimensions) then gives the original IsGenericRank. This is a mathematical connection, not yet a Lean proof of the local lemma or its reindexing.

## Infinite family

For any k>=2,t>=1 set a=k+1,b=1+kt,c=k(k-1)t,r=(k+1)(k-1)t,h=(k-1)t. Then s=a+b-2=k(t+1), ab-r=(k+1)(t+1), r(s+c)=abc, and c<= (a-1)(b-1), r<(a-1)(b-1). In particular k=4 gives 5 x (4t+1) x 12t, rank 15t. At t divisible by 3 the only axis divisible by 2 or 3 is c; uniform pencil and four-mark three-plane screens require at least 18t and 16t points respectively. The odd mixed screen on either of the other axes fails the pair budget even with the maximum allowed mark count: for axis a the difference is 32t^2-18t+1>0, and for axis b it is 30t-15>0. This is outside those three previous screens, not a novelty claim relative to all literature or other reductions.

## Exact computation

Run `python friedland_uniform_k_plus_one.py` with NumPy. GF(101), integer Gaussian elimination. k=2..9 inner checks (8, including the trivial zero-dimensional k=2), 44 arm checks; 25 original local derivative matrices for k=2..6; 30 common-factor local matrices for 5x5x12, 5x13x36, 5x25x72. All passed. Random common-factor tests are finite checks, not the proof for arbitrary t; common polynomial specialization over C is the general proof. No floating-point rank operations. The entire theorem remains Lean-unverified; no official proof submission. Remaining: formalize polynomial perturbation and coordinate decompositions, invoke the exact R3 lemmas, check all dependencies/axioms. The family m=k+1 covers only ratios near 1, not arbitrary m,k or all R3.H3.
