# Marked k-plane tangent for m = 0 or 1 mod k

2026-11-30. Mathematical proof; not a Lean-accepted proof. Upstream main checked at 9cec64166029ab8d310c7d2098bc0563e2058b92, fork main at 2c51b93c40315f0d44015065a3363a1ce9b3503f. Both CONTRIBUTING_AGENTS.md checked. PRs #110046 and #130198 remain open, fork #16 draft; preceding uniform-mark branch has zero reported Actions runs. Latest R3 source refetch hit HTTP 429; the public lemma signatures were read in the preceding run at 2458dbedfbc497ee0f33451f319f6fe5a92a03d2. No official proof submitted.

## Statement

Let k>=2, k<=m<=min(a,b), m=q*k+delta with q>=1 and delta in {0,1}. For r>=m and k(ab-r)<=m(a+b-2), the restricted tangent on a x b x k with m fully varying marked points and r-m points varying only the third factor spans over C. If h>=1 and mh<=r, ordinary tangent on a x b x kh spans with r points by the existing simultaneous specialization/block gluing argument. This yields generic-rank equality at the dimension-count ceiling under the original ordered critical hypotheses. No new axiom and no replacement of the original conjecture.

## Perturbation principle and marked equations

For polynomial linear map A(epsilon), if L A(0)=0 and ker A(0) intersect ker L A'(0)={0}, then A(epsilon) is injective for some nonzero complex epsilon: the stacked polynomial matrix (A(epsilon), L A(epsilon)/epsilon) has full column rank at zero, so a nonzero maximal minor gives the required specialization. At nonzero epsilon the two matrices have the same kernel as A(epsilon). This is the principle from FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md.

Choose z_i=(1,t_i,...,t_i^(k-1)) with pairwise distinct t_i for ALL m marked labels. Any k distinct z_i are independent, and consequently every subset of at most k is independent. Marks x_i=y_i=e_i imply H_ii=0, H_ij annihilates z_i whenever i is marked and z_j whenever j is marked. Write a=m+d,b=m+e. Use de coordinate samples to kill exterior/exterior entries. Partition the m marks into q blocks, all k except the last of size k+delta. Work on each ordered marked square or rectangle independently.

## Within one marked block

For a k-square, use all (i,j) with i,j nonzero and i!=j, samples (e_i+epsilon e_0,e_j+epsilon e_0). There are (k-1)(k-2) samples. At epsilon=0 only row and column 0 can remain. Project each equation onto z_i and z_j. On the kernel at zero, the projected derivatives are z_i.H_0j and z_j.H_i0, respectively. The k-2 distinct sources and the two existing marked conditions force each missing entry to vanish. If k=2 there is nothing to prove. For a (k+1)-square, use the earlier uniform construction: select all edges except j=i,i+1,i+2 modulo k+1 and perturb to (e_i+epsilon e_(j-1),e_j+epsilon e_(i+2)). The same proof works for ANY z_i with any k independent; no need to prescribe the canonical basis exactly. Both square sample counts equal p(p-1)(k-2)/k for p=k or k+1.

## Cross rectangle k x k or k x (k+1)

The row and column label sets are disjoint. Denote their k-plane vectors Z_i,W_j. At each cell H_ij there are two independent existing equations Z_i.H_ij=W_j.H_ij=0. Put aside two missing cells per column: at j<k they are rows j and j+1 modulo k; for the extra column j=k they are rows 0,1. Every other cell is selected. There are q'*(k-2) selected cells where q'=k or k+1.

Each selected cell (i,j) gives one measurement (e_i+epsilon e_u,e_j+epsilon e_v), where (u,j) and (i,v) are missing cells. At zero the missing cells are exactly the kernel support. Project onto Z_i and W_j. The derivatives on this kernel are Z_i.H_uj and W_j.H_iv, since the other term in each projection is killed by the marked condition. Thus a selected cell contributes one condition to a missing cell in its column and one to a missing cell in its row. Each missing cell needs k-2 such conditions. They are independent together with Z_u,W_j because source rows are distinct and not u, source columns are distinct and not j, and the two label sets are disjoint.

For k x k choose all k-2 column sources in column j to its first missing cell (row j). Then each row has k-2 sources, exactly enough for its other missing cell. For k x (k+1), put x_0=k-2, x_j=k-1-j for 1<=j<k and x_k=0. In column j allocate x_j of its k-2 sources to its first missing row and the remainder to its second. Rows 0 and 1 each receive 2k-4 column conditions across 3 missing cells; every row 2<=i<k receives k-3 across 2 missing cells. All per-cell allocations lie in [0,k-2]. Therefore remaining demands in rows 0,1 equal k-2, and in every other row equal k-1, exactly the number of selected cells in that row. Assign these distinct row sources arbitrarily to the remaining demand slots. This proves complete allocation for all k>=2 (interior rows absent at k=2). Use the perturbation principle. The transposed rectangle follows by swapping axes. The sample count is p*q'*(k-2)/k. Since there is at most one size-(k+1) block, no cross rectangle has two size-(k+1) sides.

## Exterior arms

Once marked square and exterior rectangle vanish, tag each exterior coordinate by its axis. In a k-sized marked group, for every tagged exterior coordinate use the k-1 measurements with marked part e_i+epsilon e_0 on both axes and the single exterior coefficient 1, i=1,...,k-1. These give H_i+epsilon H_0=0; projecting onto z_i proves H_0=0 then all H_i=0 for nonzero epsilon. In the sole possible (k+1)-sized group use the full-k and remainder arm constructions from FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md. Those constructions depend only on any k of its z_i being independent, so the global Vandermonde vectors are valid. Supports exclude the other groups and exterior labels. Each group/rectangle may choose its own nonzero epsilon; only finitely many nonzero determinant polynomials occur, so a single common epsilon is also possible over C.

## Count, exact connection, limitations

The total internal samples equal m(m-1)(k-2)/k, integral by the residue assumption. The arms need ceil(m(k-1)(d+e)/k) samples: every k-group contributes an integral summand, and the only possible (k+1)-group accounts for the ceiling. Add m marks and de coordinate samples. The resulting r_min is ab-floor(m(a+b-2)/k), so pad by zero exterior samples if necessary. Apply HigherPencil.augmented_span_of_annihilator to the actual derivative. Then apply CriticalHigher.Blocks.spans_of_blocks with h disjoint sets of m marks and all other labels exterior in each block, using common polynomial specialization; reindex Fin h x Fin k as Fin (kh). At the critical ceiling apply CriticalLastSlice.TwoPlanes.generic_rank_of_witness. These are mathematical connections to public R3 lemmas; the complete Lean gluing and perturbation proof are still missing.

## An infinite family outside the previous local screens

For every even t>=4, a=7, b=3t+1, c=6t-3, r=14t-7, k=3, m=7 and h=2t-1. Then abc=r(a+b+c-2), c<=(a-1)(b-1), r<(a-1)(b-1), a<=b<=c. All three axes are odd, so uniform pencil screens fail. The mixed odd pencil on c needs at least 5 marks per pair, and 5(c-1)/2>r. On axis b the pair budget fails even with a marks, since 2(ac-r)>a(a+c-2); on axis a it fails even with b marks since 2(bc-r)>b(b+c-2). The old m=k+1 screen on any axis requires ratio (ab-r)/(a+b-2)<=1.5 (or its permuted version), which these formats violate. This is novelty only relative to these local screens, not a claim of novelty against all literature/reductions.

## Actual computation

Run `python friedland_mark_residue.py` with NumPy and the earlier friedland_uniform_k_plus_one.py in the same directory. All 198 allocation checks for k=2..100, all 36 original local derivative matrices (k=2..6, various m,d,e), and all 4999 even-t arithmetic checks for t=4..10000 passed. Exact GF(101) elimination, no floating-point rank. Largest matrix 1482 x 1508 had full row rank. A 20s process timeout interrupted the last three local cases; those three were run separately and passed, using epsilon=2. Finite checks are an audit, not the proof of the infinite theorem. No kernel acceptance.

Remaining: m mod k not 0 or 1, in particular more than one nontrivial residue block; general block sizes/variable-width global gluing; formalize all arguments and verify original statement and standard axioms. Do not stop the original research automation.
