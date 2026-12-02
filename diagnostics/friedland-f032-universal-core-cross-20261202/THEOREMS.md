# Friedland research F-032 (manual): uniform marked core, cross-width obstruction, and compressed exact certificates

**Date:** 2026-12-02 (JST). **Scope:** complete paper proofs of five unconditional linear-algebra statements; exact finite-field certificates extending F-031 to n=9 and n=10. **No new Lean kernel acceptance; the original Friedland conjecture remains open.**

## Definitions and original tangent equation

Fix a field K of characteristic zero (for the main existence theorem K=C), let V=K^n and A=K^p, B=K^d. The linearized rank-one tensor map at (x,y,z) has image

    δx⊗y⊗z + x⊗δy⊗z + x⊗y⊗δz.

In the F-031 marked-frame local model, nonzero-third marked points are indexed by row/column labels; other dummy points have third factor zero and contribute only x⊗y⊗δz. A tensor H in the dual annihilator vanishes on these tangent vectors. Nothing below substitutes an arbitrary independent matrix for the *rank-one* dummy products.

## Theorem A: the marked core C(n,n) has an explicit witness for every n>=3

Let the first two spaces have dimension n, and let z_0,...,z_(n-1) form any basis of K^n. Take n marked points

    (e_i,e_i,z_i) for i=0,...,n-1.

Put R=(n-1)(n-2). For every integer ℓ=1,...,R, add the dummy rank-one point

    x_ℓ = (1,ℓ,ℓ²,...,ℓ^(n-1)),
    y_ℓ = (1,ℓ^n,ℓ^(2n),...,ℓ^(n(n-1))),
    z_ℓ = 0.

The tangent spaces at these n+R points span the whole K^n⊗K^n⊗K^n. In particular, this discharges the exact mathematical C(n,n) seed of the F-031 marked-frame reduction for every n, and not just the former finite checks n<=8. Note that the n+R terms need not equal the critical rank of an n×n×n tensor; this is a *marked local seed*, not the full Friedland conjecture.

**Proof.** Let H be a dual tensor annihilating all these tangents and write H_ij∈(K^n)* for its (i,j) cell. Marked third variations force H_ii=0. Marked first and second variations force H_ij(z_i)=H_ij(z_j)=0. For each p, form the one-variable polynomial

    F_p(X) = Σ_{0<=i,j<n} H_ij(z_p) X^(i+n j).

Every dummy's third variation gives F_p(ℓ)=0 for ℓ=1,...,R. The coefficient of X^(i+n j) vanishes whenever i=j or i=p or j=p. Thus F_p has at most (n-1)(n-2)=R possible distinct monomials. The generalized Vandermonde matrix of their exponents evaluated at the R positive distinct integers 1,...,R has full column rank over R, hence over C. (Elementary proof: a nonzero *real* polynomial with k monomials has at most k−1 positive real roots by Descartes' rule of signs; for complex coefficients separately apply this to its real and imaginary parts.) Therefore F_p≡0. Distinct exponents i+n j imply H_ij(z_p)=0 for all i,j,p. Since the z_p are a basis, H_ij=0, hence H=0. The tangent map is surjective. QED.

The polynomial rank argument uses no random choices, genericity conjecture, finitely sampled n, or unverified third-factor independence. Over characteristic-p fields the same construction may be used when the stated generalized Vandermonde determinant remains nonzero; the proof over C is unconditional.

## Theorem B: structural cross-width obstruction for every n>=max(d,3)

Take n marked row labels and d marked column labels, with arbitrary third vectors z_i and w_j in K^n. On the n×d cross sector, marked variation equations for a dual H are H_ij(z_i)=0 and H_ij(w_j)=0. Introduce R=d(n-2) dummy points (x_t,y_t,0) with arbitrary first/second factors; their only equations are Σ_ij x_t(i)y_t(j)H_ij=0 as vectors of (K^n)*.

Then, irrespective of the dummy and mark coefficients, the annihilator of the **full actual cross-sector tangent map** has dimension at least

    max(0, d(n-2d)).

In particular, when n>2d, no such rank-sharp d(n-2)-dummy cross seed can be full rank. Thus a proposed partition of the F-031 X(n,M) seed into separate column blocks with d<ceil(n/2) is *mathematically impossible* at the expected per-block term budget.

**Proof.** Let S⊆K^(n×d) be the linear span of the R rank-one matrices x_t y_t^T, and put U=S^perp. As dim(S)≤R, h:=dim(U)≥nd−R=2d. Writing H in a third-mode basis as H=(H^(1),...,H^(n)), the dummy equations say each H^(k)∈U. This is an nh-dimensional space. All n row-mark constraints together impose at most nd scalar linear equations, leaving at least nh−nd dimensions. For a column mark j, the vector Σ_k (w_j)_k H^(k) lies in U and is required to vanish in its jth column. The jth-column projection of U has image dimension ≤h, so the d column marks impose at most dh further independent equations. Hence

    dim kernel ≥ nh−nd−dh = (n−d)h−nd
               ≥ (n−d)2d−nd = d(n−2d),

since n≥d. If the right side is negative, replace it by the trivial lower bound zero. QED.

**General R variant.** The same proof shows for arbitrary R dummy terms, n>d,

    dim kernel ≥ max(0, (n−d)(nd−R)−nd).

A necessary condition for full cross-sector rank is therefore

    R ≥ ceil(nd − nd/(n−d)).

At R=d(n−2) this condition is strictly stronger than the naive output dimension count exactly when n>2d.

## Theorem C: exact n*d-dimensional quotient test for flat Vandermonde dummy factors

Let p be a prime larger than max(n+d,N) and N=d(n−2); choose N distinct λ_l∈GF(p) and mark vectors z_i=(1,α_i,...,α_i^(n-1)) (i=0..n-1), w_j=(1,β_j,...,β_j^(n-1)) (j=0..d-1), with all n+d parameters distinct. Take the actual dummy rank-one factors

    x_l(i)=λ_l^i, y_l(j)=λ_l^(n j), z_l=0.

These N rank-one matrices are independent because their flattened rows are evaluations of every monomial of degree 0,...,nd−1 at distinct λ_l. Their annihilator U⊆GF(p)^(n×d) is naturally the 2d-dimensional polynomial space

    { P(Z)G(Z) : deg G < 2d }, P(Z)=∏_l(Z−λ_l),

under coefficient identification Z^(i+n j) ↔ matrix entry (i,j). If the first n mark vectors form a basis, work in the associated dual third-mode coordinates. Let

    U_i={M∈U: ith row(M)=0},

and express each w_j as w_j=Σ_i c_(j,i) z_i (Lagrange interpolation of monomial vectors). Then the actual cross-sector tangent matrix has full row rank **if and only if** the smaller linear map

    Φ: ⊕_(i=0)^(n−1) U_i → ⊕_(j=0)^(d−1) K^n,
    Φ((M_i))_j = Σ_i c_(j,i) column_j(M_i)

is injective. This is an *exact kernel identification*: each original dual tensor annihilating dummies corresponds to n matrices in U; row marks impose U_i; column marks are precisely Φ=0. No approximation or assumption of a generic rank is used.

For the concrete λ_l=l, α_i=i+1, β_j=n+j+1 in GF(1009), all tested row projections U→K^d are surjective, so dim U_i=d and Φ is an nd×nd square matrix. It is obtained from coefficients of P and nullspace bases of the d×2d row-projection matrices. The provided verifier constructs Φ and checks its exact rank. This compresses, for example, X(9,17) from a 1071×1071 residual determinant to a **153×153** determinant. Whether det Φ≠0 for every n≤2d with these explicit λ,α,β is still **open**.

## Theorem D: the marked cross seed X(n,n) also holds for every n>=3

Let A=B=V=C^n, with row marked third vectors z_i=e_i for i=0,...,n-1. The column marked third vectors are w_j(ε)=e_j+ε e_((j+1) mod n). Use R=n(n−2) zero-third dummy rank-one points with

    x_ℓ=(1,ℓ,...,ℓ^(n−1)), y_ℓ=(1,ℓ^n,...,ℓ^(n(n−1))), z_ℓ=0,
    ℓ=1,...,R.

In the n×n cross sector, the actual tangent map has exactly n³ input columns: n² row-mark variations, n² column-mark variations, and nR dummy third variations. **For all but finitely many complex ε, this n³×n³ matrix is invertible.** In particular there is a *positive integer* ε in {1,...,n²+1} at which it is invertible. Hence the mathematical seed X(n,n) is true for every n>=3; this closes another whole unbounded family of F-031 conditions without finitely many n checks.

**Proof.** Consider a dual tensor H=(H_ijk) annihilating the marked and dummy tangent maps. The row marks impose H_(i,j,i)=0 for every i,j. The column mark j imposes H_(i,j,j)+ε H_(i,j,j+1)=0 for all i (cyclic third index). Dummy ℓ imposes Σ_(i,j)ℓ^(i+n j) H_ijk=0 for every k.

At ε=0 these equations separate by third coordinate k. For a fixed k, H_(i,j,k) may be nonzero only for i≠k and j≠k: there are K=(n−1)²=R+1 permitted monomials Z^(i+n j). The R equations at ℓ=1,...,R form an R×(R+1) generalized Vandermonde matrix with independent rows and with **every** R-column submatrix invertible. Thus its kernel is exactly one-dimensional, generated by a coefficient vector v_k whose every permitted coordinate is nonzero. The full ε=0 dual kernel has dimension exactly n, with its kth basis vector supported on third slice k.

Suppose the determinant of the actual tangent matrix were the zero polynomial in ε. Over C(ε) there would be a nonzero dual kernel vector H(ε). Clearing denominators and dividing out its largest common power of ε gives a polynomial vector with nonzero constant term H(0). Its zero-order equations place H(0) in the n-dimensional kernel just described, hence H(0)=Σ_k c_k v_k.

But for every column label j, the row-mark equation at the diagonal cell (i,j)=(j,j) gives H_(j,j,j)(ε)=0 *identically*. The corresponding column-mark equation is H_(j,j,j)(ε)+ε H_(j,j,j+1)(ε)=0. Since ε is invertible in C(ε), it forces H_(j,j,j+1)(ε)=0 identically. Thus H_(j,j,j+1)(0)=0. In the unique ε=0 kernel slice k=j+1, the coefficient at cell (j,j) is **nonzero** (j≠j+1, so (j,j) is one of the K permitted monomials), whence c_(j+1)=0. Cycling j through all residues gives c_k=0 for every k, contradicting H(0)≠0. Therefore the determinant polynomial is nonzero.

Only the n² column-mark variation columns depend on ε and each depends linearly, so deg det≤n². It cannot vanish at all n²+1 distinct positive integers; hence the asserted integral ε exists. QED.

The displayed witness may not itself satisfy the stronger `all n third marks of the 2n points are independent` convention used in some papers. That convention is a nonempty Zariski-open condition on the third factors; full rank is also nonempty Zariski open by this theorem. Their intersection is nonempty in affine parameter space over C, so the exact F-031 generic marked seed follows without weakening its definition. This argument does not imply that the generic point may be restricted to one prescribed Vandermonde curve (a separate issue); F-031's local theorem only needs generic marked vectors.

**Independent exact checks:** For n=3,...,13, original n³×n³ GF(1009) cross tangent matrices have rank n³−n at ε=0 and rank n³ at ε=1 and ε=2. Separately the *compressed* n²×n² quotient test, with z_i=e_i and w_j=e_j+ε e_(j+1), has rank n²−n at ε=0 and n² at ε=1 for **all n=3,...,31**. These computations corroborate, but are not premises of, the infinite characteristic-zero proof.

## Theorem E: a uniform small-cokernel bound for every larger core C(n,n+j)

Fix n>=3, j>=0, M=n+j and R=ceil((n−2)*M*(M−1)/n). Choose M marked first/second factors (e_i,e_i) and any M third factors z_i such that some n of them are linearly independent (e.g. distinct generic Vandermonde vectors). Choose R zero-third dummy factors

    x_ℓ(i)=ℓ^i, y_ℓ(j)=ℓ^(M*j),   ℓ=1,...,R.

Then the exact dual annihilator of the actual marked-core tangent map has dimension at most

    n * floor(2*j*(n+j−1)/n).

In particular, for every n>=3, when j=1 the annihilator is at most 2n-dimensional. **This is a rigorous upper bound, not a claim that it is zero.** For j=0 it recovers the unconditional C(n,n) theorem.

**Proof.** Fix any n indices p such that their marked z_p form a basis of the n-dimensional third space. For each such p, the polynomial F_p(Z)=Σ_(i,j) H_ij(z_p)Z^(i+M*j) is supported only on the (M−1)(M−2)=K off-diagonal cells not involving mark p. The R dummy derivative equations force it to vanish at all R distinct positive integers. Hence the subspace of possible coefficient vectors of F_p has dimension at most max(K−R,0) by full rank of the generalized Vandermonde evaluation matrix on any min(K,R) columns. The map from H to the n coefficient vectors F_p is injective because the selected z_p form a basis and the exponents i+M*j are unique. Thus dim ker(tangent dual)≤n max(K−R,0). Finally,

    K−R = floor(K − (n−2)*M*(M−1)/n)
        = floor(2*(M−n)*(M−1)/n)
        = floor(2*j*(n+j−1)/n).

QED. The integer identity was independently checked for 3≤n≤99 and all 0≤j<n; the proof is algebraic and holds for all n,j. This bound is the new starting point for proving C(n,n+1) with a reduced 2n-dimensional residual. No kernel acceptance or all-j nondefectivity is claimed.

## New exact finite seed results: n=9,10

The older F-031 proof reduces the *arbitrary number of marked points and exterior widths* at a fixed third-mode dimension n to 2n seed conditions C(n,M),X(n,M), n≤M≤2n−1, including the prefix-independence clause for C. This F-031 reduction is paper mathematics, not Lean-kernel acceptance.

- At n=9, all 9 C(9,M) and all 9 X(9,M), M=9,...,17, passed exact GF(1009) rank verification: **18/18**. The C seed checks include the required prefix rank. Cross seeds use the *explicit* flat Vandermonde factors above; no randomized search. The largest C(9,17) has rank 1904/1904 and prefix rank 1899/1899; X(9,17) has 1071/1071.
- At n=10, all 10 C(10,M) and all 10 X(10,M), M=10,...,19, passed exact GF(1009) rank verification: **20/20**. The C seeds use the same flat Vandermonde factor formula and include prefix ranks. The largest C(10,19) has rank 2736/2736 and prefix rank 2730/2730; X(10,19) has 1520/1520, and its compressed quotient test is 190/190.
- For n=3,...,31 and d=ceil(n/2), the explicit quotient Φ with this factor formula has rank nd/nd over GF(1009). In all tested n>2d at d=2,3,4 up to n=15, actual deficiencies attain the rigorous lower bound d(n−2d). This is finite evidence, **not** proof that the Vandermonde construction works for all n,d.
- Independent original cross-sector tangent matrices and quotient Φ agree in rank for (n,d)=(5,2),(7,3),(9,4),(9,5),(9,9). E.g. rank 320/324 at (9,4) and 405/405 at (9,5).
- Original marked local tangent checks at n=9,a=11,b=18,R=165 and n=10,a=12,b=20,R=204 are full rank 1782/1782 and 2400/2400 over GF(1009). These are direct finite examples, not the infinite proof.

**Conditional global implication of F-031.** If the all-mark-count/all-exterior-width reduction in F-031 is valid as stated, the new 18/20 modular certificates discharge its fixed n=9/10 finite hypotheses. It then gives, among other cases, the strict rectangular arithmetic families

    n=9 : (a,b,c)=(11,18+9t,135+72t), r=165+88t;
    n=10: (a,b,c)=(12,20+10t,170+90t), r=204+108t,
    for all integers t>=0.

For both, a+b+c−2=n*b, c is a multiple of n, the parameter-count ceiling equals r=a*c/n, and c<(a−1)(b−1). One partitions c into c/n blocks of n slices, with a disjoint marked labels per block; the F-031 local result plus polynomial simultaneous specialization gives the upper bound, and the standard dimension count gives the lower bound. The F-031 bridge and these statements have not been kernel-checked in the current session. Do not call them an unconditional full Friedland proof.

## Reproduction

All of the following files accompany this note (standard Python, NumPy and Numba):

- friedland_cross_small_width_obstruction_audit.py and its log: GF(1009) full residual ranks for d=2,3,4, plus bound checks.
- friedland_cross_quotient_certificate.py and friedland_compressed_large_validation.log: exact coefficient polynomial and Lagrange-based quotient matrices.
- friedland_cross_original_restricted_verify.py and its log: original cross-sector Jacobian versus Φ.
- friedland_cross_seed_n9_audit.py and friedland_cross_seed_n9_audit.log: the nine n=9 explicit X seeds.
- friedland_core_n9_seed_audit.py and its log: the nine n=9 C seeds (deterministic SHA factors).
- friedland_core_flat_probe.py, friedland_core_flat_n10.log, friedland_n10_core_m19.log: the ten n=10 C seeds (explicit flattened Vandermonde factors).
- friedland_n10_cross_quotient_audit.py and its log: the ten n=10 X seeds in small quotient form.
- friedland_local_marked_global_endpoint.py and its log: direct original local tangent matrices in two endpoint formats.

All finite-field claims can be verified via a nonzero maximal minor mod p. No float-based rank computation, random matrix oracle, hidden Lean axiom, or checker bypass is involved. Polynomial root-count proofs above are characteristic zero; the explicit finite-field checks use p=1009. GitHub official PR #169348 remained open at the previous verified snapshot, and is unaffected by this research note.

## Outstanding obligations

1. Prove the exact reduced Φ for all n,d>n under a uniform explicit parameter choice (the d=n seed is now proved by Theorem D); in particular for n+1<=d<=2n−1 under a uniform explicit parameter choice, or find a formula counterexample; this would remove a substantial family of F-031 X seeds.
2. Prove C(n,n+j) for arbitrary n and j=1,...,n−1; Theorem E bounds the remaining cokernel by n*floor(2j(n+j−1)/n) and by 2n when j=1, but has not killed it. Theorems A/D close j=0. Sparse interpolation bounds show every p-evaluation has at most 2j(n+j−1)/n degrees of freedom but do not yet force zero.
3. Formalize the core sparse-Vandermonde proof and cross quotient in Lean 4 under the original private marked/tangent definitions, ensure no sorry or additional axioms, and re-run the official checker.
4. The original conjecture still needs all dimensions and all other reduction leaves; no full proof is claimed.