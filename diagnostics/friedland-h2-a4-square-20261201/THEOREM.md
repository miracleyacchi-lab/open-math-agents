# Friedland residual square family: all first-axis-four cases

**2026-12-01 — self-contained mathematical proof, not yet Lean-kernel checked.**
Target: the `a=4` subfamily of `H2` in upstream reduction PR
[`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1`](https://github.com/lefttosolve2/open-math-agents/pull/169348).
The source of that PR quantifies `4 <= m` in this case. The result below actually holds for every `m >= 3`. This is a **known mathematical non-defectivity range** in the literature (`a<=4`); the contribution here is a self-contained, computer-auditable *bounded-integral tangent witness* argument suited to the exact reduction statement. It is not a new proof of the entire original Friedland conjecture.

## The theorem

Let `m >= 3`, `r = 2*m-1`, `N=4*m*m`, and `D=2*N+1`.
There exist three arrays of **nonnegative integers**

    x[t,i]   (0 <= t < r, 0 <= i < 4),
    y[t,j]   (0 <= t < r, 0 <= j < m),
    z[t,k]   (0 <= t < r, 0 <= k < m)

all **strictly less than D**, such that for every complex tensor
`T in C^4 tensor C^m tensor C^m` there are complex arrays `u,v,w` with

    T[i,j,k] = sum_(t<r) [ u[t,i]*y[t,j]*z[t,k]
                              + x[t,i]*v[t,j]*z[t,k]
                              + x[t,i]*y[t,j]*w[t,k] ].

Equivalently, the affine tangent spaces at `r` decomposable tensors span
`C^4 tensor C^m tensor C^m`. This is literally the `a=4` clause of the unproved `H2` from the stated PR, because

    ceil(4*m*m / (4 + 2*m - 2)) = 2*m-1  (m>=2).

No convergence, generic-position axiom, or unproved infinitely many-width certificate is required.

## Tangent notation

Write `V=C^4`, `W=Z=C^m`. Given `r` triples `(x_t,y_t,z_t)`, define

    A_m(x,y,z) : (V ⊕ W ⊕ Z)^r → V ⊗ W ⊗ Z,
    A_m(du,dv,dw) = sum_t du_t⊗y_t⊗z_t
                                + x_t⊗dv_t⊗z_t
                                + x_t⊗y_t⊗dw_t.

A matrix row indexed by `(i,j,k)` has the three coefficients
`y[t,j]*z[t,k]`, `x[t,i]*z[t,k]`, and `x[t,i]*y[t,j]` in the appropriate
columns. Full row rank is equivalent to the theorem's tensor identity.

## Base case m=3: literal 36x36 integer minor

Use `r=5` triples with rows indexed by t=0,...,4:

    X = [[4,1,0,1],
         [2,4,2,0],
         [1,3,4,3],
         [4,0,4,0],
         [2,1,1,3]];

    Y = [[1,2,1],
         [0,3,2],
         [3,3,4],
         [2,1,3],
         [4,4,4]];

    Z = [[3,1,1],
         [0,0,1],
         [1,2,2],
         [3,4,4],
         [3,4,1]].

Order rows lexicographically `(i,j,k)` and columns by each t's
`(du_t[0..3], dv_t[0..2], dw_t[0..2])`. The zero-based columns

    [0,1,2,3,4,5,7,8,10,11,12,13,14,15,17,18,20,21,22,23,
     24,25,27,28,30,31,34,35,38,40,41,42,43,44,45,47]

form a 36x36 submatrix whose **exact integer determinant** is

    -25624958282852047257600000 != 0.

Its residue modulo 101 equals 24. Thus the tangent matrix has rank 36
over `Q`, `C`, and `F_101`. `verify_a4_base.py` rebuilds this matrix
entry-by-entry with the Python standard library and independently
computes its full-rank pivot columns plus finite-field determinant;
`verify_integer_minor.py` computes the exact determinant with SymPy.

## Induction invariant and its nonempty Zariski-open set

For arbitrary `m>=2`, fix a *surjective* linear map
`pi: V → E=C^2`, with `K=ker(pi)` of dimension 2. For old points define

    U_Z = span{pi(x_t)⊗z_t | 0<=t<2m-1} ⊆ E⊗Z,
    U_W = span{pi(x_t)⊗y_t | 0<=t<2m-1} ⊆ E⊗W.

Property `Q_m` means that each U has dimension exactly `2m-1`, and
its unique (up to nonzero scalar) annihilating bilinear form

    alpha_Z ∈ E*⊗Z*,   alpha_W ∈ E*⊗W*

has rank 2 as a linear map `Z→E*` and `W→E*` respectively.

`Q_m` is a **nonempty Zariski-open condition** on the coordinates of the
`2m-1` triples. For nonemptiness choose a basis `u,v` of E and basis
`e_1,...,e_m` of W and Z and choose `pi(x_t),y_t,z_t` for the `2m-1`
triples to be

    (u,e_j,e_j),           j=2,...,m       (m-1 points),
    (v,e_j,e_j),           j=1,3,...,m     (m-1 points),
    (u+v,e_1-e_2,e_1-e_2)                 (1 point).

The projected pure tensors are independent and span the hyperplane
whose normal is the rank-two bilinear form

    alpha(u,e_1)=1, alpha(v,e_2)=1, all other basis coefficients zero.

To see openness rigorously, the `2m-1` spanning rank is detected by a
nonzero maximal minor. On a chart where this minor is nonzero, the
unique normal is given by maximal signed cofactors of the transpose
matrix. Rank two is detected by at least one nonzero `2x2` minor of its
`2xm` cofactor matrix. Thus `Q_m` is the union of basic nonvanishing
sets of polynomial expressions, and the explicit point above proves it
is nonempty.

The tangent-surjectivity condition `F_m` is also Zariski open, since it
is the union of nonvanishing maximal tangent minors. It is nonempty at
m=3 by the base certificate; the induction below makes it nonempty at
all later m. Since affine parameter space over C is irreducible, any two
nonempty Zariski open subsets meet. Equivalently, pick a nonzero minor
polynomial detecting each property, multiply them, and specialize the
nonzero polynomial over the infinite field C. Therefore **at each stage**
there exist old points satisfying both `F_m` and `Q_m`. We do **not**
claim that the particularly specialized lifted points themselves satisfy
`Q_(m+1)`; a fresh choice in the open intersection supplies them.

## Width growth lemma: `F_m and Q_m` imply `F_(m+1)`

Let `W'=W⊕C*e`, `Z'=Z⊕C*f` and choose a basis `k_1,k_2` of `K`.
Embed the `2m-1` old triples in `V×W'×Z'` by extending their W and Z
coordinates by zero. Add two new points

    P = (k_1, e, f),
    Q = (k_2, e+y_0, f+z_0),

where `y_0∈W`, `z_0∈Z` will be chosen below.

Decompose the new target tensor space into four disjoint blocks

    B00 = V⊗W⊗Z,
    B10 = V⊗(C e)⊗Z,
    B01 = V⊗W⊗(C f),
    B11 = V⊗(C e)⊗(C f).

1. The old original tangent variations span **all** `B00` (`F_m`).
2. The old triples' variations in the newly added W and Z coordinates
   span respectively `U_Z` in `B10` and `U_W` in `B01` (before pi).
3. The `du` variations at P span all of `B11`. Its `dw` variations
   give `k_1⊗Z` in `B10`, and its `dv` variations give `k_1⊗W` in `B01`.
4. Modulo `B00`, variations `dw,dv` at Q similarly give `k_2⊗Z`
   and `k_2⊗W` in the two cross blocks.

Thus, modulo the tangent vectors already listed, the remaining quotient
is exactly

    [(E⊗Z)/U_Z] ⊕ [(E⊗W)/U_W],

of **dimension 1+1=2**. In this quotient, an arbitrary variation
`dx ∈ V` of the first factor at Q maps to

    ( alpha_Z(pi(dx),z_0),  alpha_W(pi(dx),y_0) ) ∈ C⊕C.

This follows by expanding
`dx⊗(e+y_0)⊗(f+z_0)` and discarding the filled `B00,B11`
parts. Since `alpha_Z:Z→E*` and `alpha_W:W→E*` both have rank 2,
choose `z_0` and `y_0` so that the linear forms

    lambda_Z = alpha_Z(-,z_0), lambda_W = alpha_W(-,y_0)

are **linearly independent in E***. Then `dx` maps surjectively onto
C², filling the last two quotient dimensions. Hence the enlarged
`(2m+1)`-point tangent map spans all `V⊗W'⊗Z'`, proving `F_(m+1)`.

Induction from `F_3` concludes `F_m` for all m>=3.

## Converting complex points into bounded nonnegative integer points

For any width m, choose a fixed square maximal minor of the tangent
matrix that is nonzero at the constructed complex points. Its determinant
is a **nonzero polynomial with integer coefficients** in all triple
coordinates. Each tangent entry is a homogeneous quadratic monomial,
so the determinant of size `N=4m²` has total degree at most `2N`.

**Finite-grid polynomial lemma.** A nonzero polynomial over C with degree
at most d in each variable cannot vanish on the full Cartesian grid
`{0,1,...,d}^s`. Proof: induction on the number of variables; regard
it as a univariate polynomial of degree <=d in the final variable. Its
coefficient polynomials must vanish on the smaller grid if it has d+1
roots at every grid point, and the induction hypothesis makes every
coefficient zero, contradiction. Total degree<=d implies each variable
degree<=d.

Apply the lemma with `d=2N`. It supplies **integer coordinates between
0 and 2N**, all allowed by `Fin (2N+1)` in the Lean H2 statement, at
which the chosen tangent minor is nonzero. The tangent map at that point
is surjective over C. Thus every T has the required tangent coefficients
`u,v,w`. This proves the theorem in the exact bounded-integral form.

## What remains

This closes the **mathematical a=4 subfamily**, in addition to the
earlier paper-level `a=3, even-m` subfamily. Neither is merged into the
upstream H2 proof or kernel-checked as a general m theorem in Lean yet.
The **entire Friedland H2** still includes all admissible square formats
with first axis `a>=8`, and the preceding H1 for first axis seven is
separately open in the upstream reduction. Neither original conjecture
nor the two-child reduction is claimed solved here.

A naive generalization of this induction with `a=2h`, `h` new points per
width and all new x factors in an h-dimensional subspace leaves an
obstruction: for sufficiently large m, `r(m)=h*m-[h(h-1)-1]` and the
cross-block quotient has `2[h(h-1)-1]` dimensions, whereas the `h`
new first-factor variations can fill at most `h²`. The inequality
`h²>=2[h(h-1)-1]` holds only for `h<=2`. Thus this **particular**
one-slice specialization does not generalize directly to `a>=6`.
This is a limitation of the method, not a counterexample to Friedland.

## Verification scope

1. Base m=3 has a literal exact nonzero **integer** 36x36 determinant;
   a separate Python standard-library program checks the same minor
   modulo 101. Both independently reconstruct every tangent entry.
2. A finite-field check confirms a concrete width3→4 lift and the two
   rank-two annihilators; this is a regression test, not the all-m proof.
3. The generic induction and integer-grid lemma are complete **paper
   mathematical proofs** above; these have **not** been kernel-checked
   by the official Lean checker. No `sorry`, axiom, or postulated generic
   tensor was used in the mathematical proof.
