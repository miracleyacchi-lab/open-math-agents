# A stronger integral 4×m×m witness: full rank and two induction normals

2026-12-01. **M (paper theorem), C (GF101 tests), NOT Lean kernel checked.**

For every m>=3, put r=2m−1. There are integer arrays x of shape r×4 and y,z of shape r×m, with all entries **0..2m+6**, such that:

1. Their tangent matrix is surjective onto C^4⊗C^m⊗C^m.
2. For the fixed projection pi:C^4→C^2 onto coordinates 2 and 3, both 2m×(2m−1) matrices [pi(x_t)⊗y_t] and [pi(x_t)⊗z_t] have rank 2m−1.
3. Their unique annihilating bilinear forms, represented by 2×m matrices, have rank **2**.

This is stronger than the previous a=4 mathematical proof which only bounded the tangent-fullness witness by 8m²; the auxiliary rank-two hyperplanes can now be retained at the same bounded integer witness. It is a partial result for H2 in PR #169348, not the full H2.

## Polynomial certificates and exact degree bound

Let F be a fixed nonzero maximal tangent minor. Its degree in a single x-coordinate is <=2m; in a single y or z coordinate <=m+4 (number of columns containing that variable).

For W=Y or Z, let C_W be the 2m by (2m−1) matrix whose t-th column is pi(x_t)⊗W_t. Rank 2m−1 means that some signed maximal minor Delta_W is nonzero. The vector of all signed maximal cofactors spans its annihilator, expressed as a 2×m matrix alpha_W. Rank 2 of alpha_W means some 2×2 minor delta_W is nonzero. Each cofactor uses each point-t column once; hence in the product Delta_W*delta_W, each individual x-coordinate or W-coordinate has degree at most 1+2=3.

Thus the product polynomial
    P=F Delta_Y delta_Y Delta_Z delta_Z
has individual-variable degrees <=2m+6 for x and <=m+7 for y,z, which are all <=2m+6 for m>=3.

## Why P is nonzero for every m

The full-tangent open set F_m is nonempty for m=3: an exact 36×36 integer determinant at five points equals -25624958282852047257600000 and is 24 mod 101. For every m, the two projection conditions Q_m form a nonempty Zariski-open set. An explicit example uses 2m−1 projected points:

- (u,e_j,e_j), j=2..m;
- (v,e_j,e_j), j=1,3..m;
- (u+v,e_1−e_2,e_1−e_2).

Both projected matrices have rank 2m−1 and their annihilator alpha has alpha(u,e1)=alpha(v,e2)=1, other entries zero (rank 2).

If F_m and Q_m hold together, decompose V=C^4=K⊕E, with K=ker pi and E=C². Extend both W and Z by one dimension and add rank-one points (k1,e,f) and (k2,e+y0,f+z0). Old tangent vectors fill V⊗W⊗Z; old projected vectors and new derivative-y/z vectors fill the new cross blocks except for a 1-dimensional quotient in each. Derivative-x at the first new point fills V⊗e⊗f; derivative-x at the second new point fills the remaining two scalar quotients because the rank-two annihilators allow choosing y0,z0 with independent linear functionals on E. Thus F_(m+1) is nonempty. Since F_m and Q_m are nonempty Zariski opens in affine space, they always intersect. This proves F_m nonempty for all m>=3 and makes P nonzero.

The finite-grid nonvanishing lemma applied to P on integer grid {0,...,2m+6} in each variable supplies a **simultaneous** robust bounded integer witness. No generic-position axiom is assumed.

## Finite-field independent regression

The local verify_a4_robust.py and RESULTS.json record exact finite-field witnesses for m=3..11 with coordinates <=2m+6, full tangent rank 4m², and both rank-two normals. These exact finite cases corroborate the formulas but do not replace the all-m polynomial proof.

**Original full a=4 proof source:** https://github.com/miracleyacchi-lab/open-math-agents/blob/research/math-results-submission-20261201/diagnostics/friedland-h2-a4-square-20261201/THEOREM.md

**Unsolved:** the universal m>=3 statement has not been formally checked in Lean; Friedland H1 and a>=8 part of H2 remain open.
