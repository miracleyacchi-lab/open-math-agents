# One shared mark: an exact linear-Hall–Rado criterion for a Friedland tangent family

2026-12-02 JST. **An unconditional linear-algebra reduction, conditional application to the target family, and exact finite-field tests. The all-parameter Friedland statement is not proved; Lean has not accepted this argument.**

## 1. One-shared-mark subfamily

Let `n>=3,t>=1` and set

```
a=n+1,
b=n*(t+1),
h=(n-1)*t+n-2,
c=n*h,
r=(n+1)*h+1.
```

These are precisely the `s=n-1` values in the general multi-remainder note. The expected dimension-count rank is `r=ceil(abc/(a+b+c-2))` and `3<=a<=b<=c<=(a-1)(b-1)`.

Fix `r` rank-one first- and second-factor pairs `(x_j,y_j)`. Partition `m*h` of their indices into `h` groups `G_g` of size `m=n+1`, with one further index `*` shared. Choose third factors for each `j in G_g` supported only on the g-th block `C^n` of `C^c`; within group g take n basis vectors plus their sum. Initially set the third factor of the shared `*` point to 0. The resulting full tangent Jacobian is `A0`; importantly, all its **third-factor derivative** columns are retained, including those of the shared point, as these columns depend only on `(x_j,y_j)`, not on the point's third factor.

All first-/second-factor variation columns for group `G_g` have support only in block g, while the third-factor variation columns can be split independently by their target third-coordinate block. Hence `A0` is block-diagonal after reordering rows and effective columns. The original previous marking method yields a universal **upper bound** that its block has defect at least 1. It is **not proved** that every block has defect *exactly* 1 for all dimensions. That exact-defect premise is required in the rest of this section.

## 2. General necessary-and-sufficient residual theorem

Let `V = direct_sum_(g in G) V_g` over an infinite field, `A0:U0->V` linear, and suppose the cokernel of `A0` is the direct sum of one-dimensional spaces `C_g`. Fix a parameter space `E`, and suppose a single shared point supplies a map `C(zeta): E->V` depending linearly on its freely chosen third-coordinate blocks `zeta_g in Z_g`. For nonzero choices of generator `lambda_g` of `C_g^*`, define a linear map

```
Phi_g: Z_g -> E*,
Phi_g(zeta_g)(e)=lambda_g(C_g(zeta_g)(e))
```

and let `S_g=range(Phi_g)`.

**Theorem.** There exists a shared-coordinate choice `zeta=(zeta_g)` for which the augmented linear map `[A0, C(zeta)]` is surjective **if and only if**

```
for every nonempty J subset G,
dim(sum_(g in J) S_g) >= |J|.
```

**Proof.** The augmented map is surjective iff its image in `coker A0 = ⊕_g C_g` is surjective. In the chosen bases this quotient map has one row for each block `g`, given by `Phi_g(zeta_g) in E*`. Since the blocks `zeta_g` can be chosen independently, the problem is precisely the existence of one vector `v_g in S_g` for each g such that the rows `(v_g)_g` are linearly independent. The linear-subspace Hall–Rado theorem gives the equivalence. An elementary self-contained proof of that theorem follows below.

**Hall–Rado proof (finite-dimensional linear version).** The necessity follows since any vectors selected from a subset J lie in the sum of its subspaces. Conversely use induction on the number of indices. If there is a nonempty proper J with `dim(sum_J S_g)=|J|`, apply induction on J to get independent representatives spanning exactly `U=sum_J S_g`. Modulo U the remaining subspaces satisfy Hall's inequality because `dim(U+sum_K S_g)-dim U>=|K|` by Hall on `J union K`. Choose independent representatives in the quotient by induction and lift them. Otherwise every nonempty proper J satisfies the strict inequality `dim(sum_J S_g)>=|J|+1`. Choose any nonzero vector `v` in one final subspace S_g (possible by the singleton Hall condition) and quotient E* by its line. Every subset of the remaining indices still satisfies Hall, since a quotient by one line decreases a subspace-sum dimension by at most one. Apply induction and lift; adding `v` gives an independent system. This proves sufficiency. The base case has one nonzero subspace and is immediate.

## 3. Exact specialization to one shared rank-one tensor point

Let W=`C^a tensor C^b` and split the third axis into `h` groups of size n. For each g let `H_g(i,j,k)` be a nonzero covector of the local cokernel `coker A0,g`, normalized arbitrarily (possible if that cokernel is one-dimensional). Fix the shared point's first/second factors `(x,y)` and allow its third factor `zeta_g=(zeta_(g,k))_k` to be chosen independently in each block. Its new first-/second-factor variation in block g is

```
(delta x,delta y) |->
    sum_(i,j,k) H_g(i,j,k) *
       (delta x_i*y_j+x_i*delta y_j) * zeta_(g,k).
```

Therefore `E=C^a⊕C^b` and `S_g` is explicitly the row span of an `n×(a+b)` matrix whose k-th row consists of

```
( sum_j H_g(i,j,k)*y_j )_(i=0..a-1),
( sum_i H_g(i,j,k)*x_i )_(j=0..b-1).
```

The matrix of the shared point has two Euler scaling dependencies modulo `A0`, so all `S_g` live inside a common quotient of dimension at most `a+b-2`. In this family `h<a+b-2`, so there is no numerical obstruction to selecting h independent rows. **Proving the Hall inequalities for all n,t and proving each base cokernel has dimension one are still open.** Their finite verification is not a proof of these generic statements.

## 4. Exact finite-field audits

`friedland_shared_one_mark_rado_audit.py` constructs the full original GF(101) tensor tangent matrix at deterministic seed `20261202` with the shared third factor initially 0, computes each block's exact left null vector over GF(101), then constructs the actual `n×(a+b)` subspace matrices and exhaustively enumerates **all nonempty** subsets of the h blocks. Every case below has 1-dimensional local cokernels, and the Hall inequalities hold for all subsets:

| (n,t) | (a,b,c) | h | all nonempty subsets | GF(101) result |
|---|---|---:|---:|---|
| (3,1) | (4,6,9) | 3 | 7 | all hold |
| (4,1) | (5,8,20) | 5 | 31 | all hold |
| (4,2) | (5,12,32) | 8 | 255 | all hold |
| (5,1) | (6,10,35) | 7 | 127 | all hold |
| (5,2) | (6,15,55) | 11 | 2047 | all hold |
| (6,1) | (7,12,54) | 9 | 511 | all hold |

Total exactly **2,978** subset-rank computations. Further, for every tested nonempty J, the observed rank is the **maximal possible**

```
dim(sum_(g in J)S_g) = min(n*|J|, a+b-2).
```

This maximal-general-position equality is a useful **precise conjectural target for generic factors**, not a theorem for arbitrary n,t. It is stronger than the Hall condition needed for surjectivity. Independently the actual whole-tensor GF(101) sharing audit gives full rank for these same tested dimensions.

## 5. Remaining mathematical obligations

1. For arbitrary n,t, exhibit first/second factors making every local A0 block's cokernel *exactly* one dimensional, or prove the generic cokernel dimension by another argument.
2. Prove, for the same common factors and a suitable shared point `(x,y)`, Hall inequalities for the subspaces `S_g`, ideally the stronger generic maximal-rank formula above. This requires a symbolic nonzero-minor construction, not testing finitely many values of n,t.
3. Combine those general geometric statements with the exact Hall–Rado theorem, bounded integer-grid specialization, and the original Lean target. Reproduce the proof using pinned Lean and its standard axiom audit. None of these remaining steps has yet been accepted.

This note is an **exact reduction of a specific infinite subfamily**, not a full proof of that subfamily nor the general Friedland conjecture.