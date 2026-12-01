# An effective integer-coordinate induction for every 4 x m x m format

2026-12-01. **Mathematical proof** and exact finite-field regressions, **not yet Lean-kernel checked**. This is a stronger effective realization of the previously established a=4 case of H2 in Friedland PR #169348. It does not solve the original full conjecture.

## The constructive theorem

For every integer m>=3, there is a triple of integer arrays X in Z^(2m-1)x4 and Y,Z in Z^(2m-1)xm, **all entries 0,...,4m+1**, satisfying simultaneously:

- The tangent matrix A_m(X,Y,Z) has full row rank 4m² over Q and C;
- For the fixed projection pi:C^4 -> C² onto the last two coordinates, the two matrices with columns pi(X_t) tensor Y_t and pi(X_t) tensor Z_t have rank 2m-1;
- Their two unique annihilators are rank-two bilinear forms in (C²)*tensor(C^m)*.

More precisely, starting from the explicit **integer** m=3 seed given in the original a=4 certificate, there is a deterministic recursion that can find a witness at width m+1 using at most **4(m+1)+1** exact full-rank tests (after at most m² elementary determinant tests for a choice of y0,z0), without global searching through all coordinate tuples. No passage to generic points or Zariski-open intersections is needed in this proof.

## Base: integer m=3 seed

Use the previously independently checked five triples:

    X=[[4,1,0,1],[2,4,2,0],[1,3,4,3],[4,0,4,0],[2,1,1,3]],
    Y=[[1,2,1],[0,3,2],[3,3,4],[2,1,3],[4,4,4]],
    Z=[[3,1,1],[0,0,1],[1,2,2],[3,4,4],[3,4,1]].

The 36x36 maximal minor with columns [0,1,2,3,4,5,7,8,10,11,12,13,14,15,17,18,20,21,22,23,24,25,27,28,30,31,34,35,38,40,41,42,43,44,45,47] has integer determinant -25624958282852047257600000, which is 24 mod 101. The projected spans have rank 5 (codimension one) and rank-two normals over F_101; therefore the same are true over Q. Base coordinates are <=4<=4*3+1.

## Exact induction over Q (no genericity step)

Let m>=3 and suppose an **integer** witness of the three properties is known. Decompose V=Q^4=K⊕E, where K is spanned by the first two standard vectors k1,k2 and E by the last two u,v. Let alpha_Y and alpha_Z be rational, rank-two annihilating forms of the old projected spans. Since their images span E*, choose **standard basis** vectors y0 in Q^m and z0 in Q^m such that the two functionals

    lambda_Y=alpha_Y(-,y0), lambda_Z=alpha_Z(-,z0) in E*

are linearly independent. Such a pair exists by rank 2: choose nonzero lambda_Z among the coordinate columns, then among the coordinate columns of alpha_Y choose one outside its span. Testing at most m² pairs suffices.

Extend old Y,Z by zero in their new coordinates. Adjoin two new points with coordinates, for a positive integer parameter h,

    P_h=(k1+h*u, e, f),
    Q_h=(k2+h*v, e+y0, f+z0),

where e,f are the new standard coordinate directions in each of W'=Q^(m+1) and Z'=Q^(m+1). Every coordinate is integer and nonnegative, and y0,z0 are basis vectors.

**At h=0, the new tangent matrix has full row rank 4(m+1)²**: the old variations fill V⊗W⊗Z; the first-factor derivative at P fills V⊗e⊗f; the Y,Z variations at P,Q fill K⊗new-old and K⊗old-new; the old off-axis variations fill the old projected hyperplanes in E⊗Z and E⊗W, leaving exactly two scalar dimensions. The first-factor variations at Q map E onto these two dimensions via the independent lambda_Z and lambda_Y, so the remaining quotient is filled.

Fix any nonzero maximal minor F(h) of this tangent matrix at h=0. It is a **nonzero integer polynomial**. The parameter h appears only in the first-factor coordinates at the two new points. Each of those points has exactly (m+1) derivative-Y columns and (m+1) derivative-Z columns. Determinants are multilinear in columns, so

    deg F <= 4(m+1).

Therefore F cannot vanish at all **4(m+1)+1 distinct positive integers** h=1,...,4(m+1)+1. Choose the first h where the new integer tangent matrix has full row rank. This test is decidable by exact integer/rational Gaussian elimination.

**For every h!=0, the new projected spans automatically have full rank and rank-two normals.** Indeed the two new projected columns are h*u⊗e and h*v⊗(e+y0), whose e-components are independent. The old projected columns occupy the old W and Z, so the total projected rank rises from 2m-1 to 2m+1. A nonzero normal for the new spans cannot restrict to zero on old W or old Z (otherwise its two e-components would vanish by the independent new columns), hence its restriction is a nonzero multiple of the old rank-two normal. Its own rank is therefore at least 2, and at most 2 by its first E dimension. This proves the induction invariant exactly.

At width m+1, the newly added coordinates are at most h<=4(m+1)+1; old coordinates were <=4m+1 and are unchanged. Therefore all coordinates satisfy the claimed bound. Induction completes the fully **effective** theorem.

## Computational regression and what is/ is not checked

The bundled `construct_a4_induction.py` chooses h using GF(101) rank tests for m=3 to 9; this suffices to certify those **finite** cases over Q because full F101 rank implies full integer rank. Observed choices are h=m-1, with y0=z0=e0 at every tested step. **The formula h=m-1 for all m is only an observation, not part of the proved theorem.** The theorem's general algorithm uses exact rational rank, not a fixed finite-field modulus.

The infinite theorem is a mathematical proof and has not been compiled by Lean. It may substantially simplify future formalization because only one-variable nonzero-polynomial root counting and exact linear algebra are needed, rather than arbitrary nonempty Zariski-open intersections. It remains a known-dimension subfamily, not a solution to general Friedland H2 for a>=8.
