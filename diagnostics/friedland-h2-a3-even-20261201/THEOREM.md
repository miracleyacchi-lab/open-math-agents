# Exact proof of the entire first-axis-3 even-width family (Friedland residual H2, partial)

**Status:** unconditional mathematical proof of the `a=3` subfamily of the unproved H2 child of PR #169348, using four *integer determinant* certificates and a nonzero-polynomial argument. **Not** a Lean-kernel proof of the H2 child in its entirety. The excluded 3×odd×odd formats remain excluded by the exact upstream statement. The original generic-rank conjecture remains open.

## Statement, with all hypotheses

For every **even** integer `m>=4`, put `r=ceil(3*m*m/(2*m+1))=3*m/2`, `N=3*m*m`, `D=2*N+1`.
There exist bounded **integer** factors

    x : Fin r -> Fin 3 -> Fin D
    y,z : Fin r -> Fin m -> Fin D

such that for every complex tensor `T : Fin 3 -> Fin m -> Fin m -> C` there exist tangent coefficients

    u : Fin r -> Fin 3 -> C
    v,w : Fin r -> Fin m -> C

with

    T[i,j,k] = sum_t (u[t,i] * y[t,j] * z[t,k]
                      + x[t,i] * v[t,j] * z[t,k]
                      + x[t,i] * y[t,j] * w[t,k]).

This is **literally** the `a=3` instance in H2 of `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1`, since it requires `3<=a<=m`, excludes `a in {5,6,7}` and the cases `(a,m,m)=(3,2p+1,2p+1)`.

## The 12x12 exact finite certificates

Use `V=C^3`, `W_A=Z_A=C^2`, `W_B=Z_B=C^2`. For a triple of rank-one points `P=(X,Y,Z)` with each matrix having **three rows**, X has 3 columns and Y,Z have 2 columns, and tangent variables are `u[t,i],v[t,j],w[t,k]`.

Explicit first block A:

    X_A = [[3,3,2],[2,1,2],[3,0,1]]
    Y_A = [[1,0],[0,3],[1,3]]
    Z_A = [[2,0],[1,1],[3,2]]

Explicit second block B:

    X_B = [[2,0,3],[1,3,2],[3,2,3]]
    Y_B = [[3,0],[1,3],[3,3]]
    Z_B = [[1,1],[1,3],[2,3]]

For a single block `P`, the `12x21` local tangent coefficient matrix has, for each `(i,j,k)` and `t`, three nonzero entries:

    [row(i,j,k), col(7t+i)]     = Y[t,j]*Z[t,k]
    [row(i,j,k), col(7t+3+j)]   = X[t,i]*Z[t,k]
    [row(i,j,k), col(7t+5+k)]   = X[t,i]*Y[t,j].

For a mixed pair of blocks `P,Q`, the `12x12` matrix (for W_P x Z_Q) has:

    [row(i,j,k), col(2t+k)]     = X_P[t,i]*Y_P[t,j]   # variations w of P in Z_Q
    [row(i,j,k), col(6+2t+j)]   = X_Q[t,i]*Z_Q[t,k]   # variations v of Q in W_P.

All other entries vanish. The selected local 12 columns and four **integer**, not floating-point, determinants are:

| Case | Selected 0-based columns (12) | integer determinant | mod 101 |
|---|---|---:|---:|
| diag A | 0,1,2,4,6,7,8,9,10,12,14,17 | -279936 | 36 |
| diag B | 0,1,2,4,5,7,8,9,10,12,14,17 | 70150212 | 56 |
| mixed A→B | all columns 0..11 | -231336 | 55 |
| mixed B→A | all columns 0..11 | 5552064 | 94 |

Every determinant is nonzero over Z, hence over C, and the four corresponding polynomial minors are not identically zero. `verify_three_blocks_exact.py` **independently** reconstructs these integer matrices from the displayed literal coordinates and calculates their exact determinants by SymPy (`domain-ge`). `three_block_certificate.py` reconstructs the minors with a separate NumPy implementation and modular elimination. Both return the displayed values. The coordinates are <=3.

## From the two finite blocks to every even width (full proof)

Let `m=2s` for any positive integer `s` (the target later restricts s>=2). Decompose:

    W = W_1 ⊕ ... ⊕ W_s, Z = Z_1 ⊕ ... ⊕ Z_s, each dim 2.

Choose for each b exactly three points `(X_bt,Y_bt,Z_bt)` whose Y and Z coordinates live in W_b and Z_b. The total number of points is `r=3s`.

The tangent map is a linear map from the variations of these 3s points to

    V ⊗ W ⊗ Z = ⊕_(b,c=1..s) V ⊗ W_b ⊗ Z_c.

Its matrix, after row and column permutations, splits **exactly** into `s^2` independent blocks, each with twelve rows:

* For `b=c`, the 12x21 local tangent matrix of the b-th triple.
* For `b!=c`, the 12x12 mixed matrix: 6 columns of variations of the third factor at points in block b, and 6 columns of variations of the second factor at points in block c.

These column groups are disjoint: a u variable goes only to diagonal (b,b), a v variable indexed by W_b at a point in c goes only to (b,c), and a w variable indexed by Z_c at a point in b goes only to (b,c). Thus selecting twelve columns of each diagonal block and all twelve of each offdiagonal block gives a square global `N x N` maximal minor. Its determinant, up to sign, is the **product** of the `s^2` local and mixed determinants.

Regard the coordinates for all `s` triples as independent formal variables. A diagonal minor is a nonzero polynomial (instantiate at A); a mixed minor for every ordered pair is a nonzero polynomial (instantiate its two variable groups at A,B, or B,A). Because a complex polynomial ring is an integral domain, their finite product `F_s` is a nonzero polynomial.

Every matrix entry is a product of two factor coordinates, so each 12x12 determinant has total degree at most 24. Therefore `deg(F_s)<=24*s*s = 2*(3*m*m) = 2N`. A nonzero multivariate polynomial of total degree <=2N over C cannot vanish on the entire Cartesian grid `{0,1,...,2N}^V`: prove by induction on the number of variables, applying the univariate fact that a polynomial of degree <=2N has at most 2N roots. Thus there is an integer coordinate specialization in the grid with `F_s != 0`.

For that specialization, the full tangent map is surjective over C, and every coordinate is an integer `<D=2N+1`; these are precisely the `Fin D` factors in the displayed H2 statement. No genericity/continuity/experimental extrapolation assumption remains. The case s=1 also works algebraically; the original residual H2 starts with m>=4 when a=3 and m is even.

Finally, `3*m*m/(2*m+1) = 3s - 3s/(4s+1)`, whose ceiling is `3s`. Hence the witness uses exactly the target number `r`. QED.

## Verification, limits, provenance

* Two independently coded finite determinant verifiers successfully reproduced all four **integer** determinants exactly.
* `check_other_axes.py` independently tested tangent ranks for 15 admissible finite H2 formats with a=3,4,8,9,10,11,12 (none of them imply infinite generality). In particular 3×4,3×6,3×8 were full rank at expected terms.
* The proof above **does** prove the entire a=3 component for every admissible m. It does not prove any of the other infinitely many first-axis cases a=4,8,... in general.
* The original Friedland conjecture, PR #169348 H2 as a whole, and the formal Lean H2 statement are **still open**. This is a paper-level mathematical proof, not yet formally written and kernel accepted in the current pinned Mathlib.