# Three-tensor tangent surjectivity: universal linear-coordinate certificate

2026-12-01. **M (complete paper proof), C (finite-field regressions); not Lean-checked, not a proof of Friedland's full conjecture.**

## Theorem

For positive integers a,b,c,r, let N=abc and B=max(b+c,a+c,a+b). At r decomposable points (x_t,y_t,z_t) consider the N by r(a+b+c) tangent-coefficient matrix A, with coefficients

- d(x_t)_i column: delta_(i,i0) y_(t,j) z_(t,k);
- d(y_t)_j column: delta_(j,j0) x_(t,i) z_(t,k);
- d(z_t)_k column: delta_(k,k0) x_(t,i) y_(t,j).

The following are equivalent:

1. There exist **complex** coordinates at which A has full row rank N.
2. There exist **nonnegative integer** coordinates all at most B at which A has full row rank over C.
3. For **every prime** p>max(B,N!), there is an F_p-coordinate tuple at which A has full row rank N.

The last implication to (2) is by (1), **not** by using the same finite-field coordinates.

## Elementary proof

If (1), fix a nonzero N×N minor F in Z[x,y,z] of A. A determinant is multilinear in columns. For a given coordinate x_(t,i), it can appear only in b derivative-y columns and c derivative-z columns; therefore its degree in F is at most b+c. Likewise, each y_(t,j) has degree at most a+c and each z_(t,k) at most a+b. Hence the degree **in each individual variable**, not just total degree, is at most B.

A nonzero polynomial over a field with individual-variable degrees at most B cannot vanish at all points of S^s for a set S of B+1 distinct values: induct on the number of variables, treating the last one as a univariate polynomial with >B roots. With S={0,1,...,B}⊂C, F has a nonzero evaluation with integral nonnegative coordinates <=B. This proves (2).

The determinant F is a sum of at most N! signed products of monomial entries with coefficient 0 or 1. Every coefficient of F therefore has absolute value <=N!. If p>max(B,N!) is prime, at least one nonzero integer coefficient of F survives modulo p, so F mod p remains nonzero. Each individual-variable degree is <p. The same finite-grid lemma over all F_p gives a full-rank F_p evaluation, proving (3). Conversely a nonzero minor modulo p at a tuple implies the lifted integer minor is nonzero over Z and C; hence (3)=>(1).

## Consequences for Friedland

For the ordered square format a≤m, b=c=m, B=2m. **Any** full-complex-tangent witness using r=ceil(a*m²/(a+2m−2)) points can be replaced by a witness with all coordinates in {0,...,2m}. This is substantially smaller than the current formal reduction's integer coordinate ceiling 2am²; it does **not** prove the missing complex nondefectivity for a>=8.

For a=4, the separate stronger theorem requires the two auxiliary projection-hyperplane conditions used by the one-width induction. The simultaneous integer-coordinate bound for **all three** conditions is 2m+6 (see A4_ROBUST.md). Tangent fullness alone already needs at most 2m by this universal lemma.

## Exact regressions, not a substitute for proof

The local friedland_linear_grid_20261201.zip contains verify_general_grid.py and result JSON. The script performs modular Gaussian elimination over F_101 and finds integer points in the claimed small coordinate ranges for (4,m,m), m=3..9, and (7,m,m), m=7..9. The mathematical theorem is the polynomial argument above. Full Friedland H2 and the original generic-rank conjecture remain open.

**No official Lean checker/CI acceptance is claimed for this new theorem.**
