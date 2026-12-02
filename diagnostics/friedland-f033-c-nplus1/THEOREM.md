# F-033 — Exact 2n×2n criterion for the first larger marked core C(n,n+1)

**Date:** 2026-12-02 JST. **Classification:** M = unconditional algebraic reduction and parameter-scaling identity; C = exact finite-field tests for n=3,...,17; O = nonvanishing for all n; **no Lean kernel acceptance, not Friedland's entire conjecture**.

## Original local problem

Fix any integer `n >= 3`, put `m=n+1`, `R=(n−2)(n+1)` and `r=m+R=n²−1`. Work over Q or C, and in an `m × m × n` tensor space. Use `m` marked rank-one factor triples `(e_i,e_i,z_i)` and `R` zero-third-factor dummy triples `(x_l,y_l,0)`, where

- `z_i=e_i` for `0<=i<n`, `z_n=∑_(p<n) gamma_p e_p`;
- `lambda_l=l` for `1<=l<=R`;
- `x_l(i)=lambda_l^i` for `0<=i<m`, `y_l(j)=lambda_l^(m*j)` for `0<=j<m`.

The actual tangent matrix `A` has `n*m²` rows and `r*(2m+n)` columns. The target F-031 marked core `C(n,m)` requires `rank A=n*m²` with `R` dummies (and full-prefix rank). Here `D_C=(n−2)*m*(m−1)=nR`, so its prefix requirement is exactly the same as full rank; there is no fractional final dummy.

## Theorem F033.1 — Exact residual equivalence (all n)

For each `p<n`, define the set of **distinct exponents**

`E_p={ i+m*j : 0<=i,j<m, i!=j, i!=p, j!=p }`.

Its cardinality is `K=(m−1)(m−2)=n(n−1)=R+2`. Let `V_p` be the `R×(R+2)` matrix

`(V_p)_(l,e)=lambda_l^e`, `l=1,...,R`, `e in E_p`.

By strict positivity and distinctness of the positive integer evaluation nodes, every `R×R` minor of `V_p` formed with increasing exponent columns is nonzero (generalized Vandermonde/Descartes rule). Thus `rank V_p=R` and `dim ker V_p=2` over Q and C. Pick **any** ordered basis `(v_{p,1},v_{p,2})` of the kernel, indexed by its corresponding (i,j) cell coefficients; nonexistent cells have coefficient zero.

Define a `2n×2n` matrix `K_n(gamma)` with rows indexed by `(row,i)` and `(column,i)`, `0<=i<n`, and columns by `(p,b)`, `0<=p<n`, `b=1,2`:

- `K_n(gamma)[(row,i),(p,b)] = gamma_p * v_(p,b)[(i,n)]` for `p!=i`, else zero;
- `K_n(gamma)[(column,i),(p,b)] = gamma_p * v_(p,b)[(n,i)]` for `p!=i`, else zero.

**Exact claim:**

`dim_C ker(A^T) = dim_C ker K_n(gamma) = 2n - rank K_n(gamma)`.

In particular the **original complete marked tangent map is surjective if and only if** `det K_n(gamma) != 0`. This is a genuine equivalence, not a mere necessary condition.

**Proof.** Let `H_ij` be the n-vector of a covector annihilating `A`. Marked third variations force `H_ii=0`. The other marked variations force `H_ij(z_i)=0` and `H_ij(z_j)=0`. For each `p<n`, introduce the scalar polynomial

`F_p(T) = sum_(i,j) H_ij(e_p) T^(i+m*j)`.

Its coefficient at `(i,j)` is zero if `i=j`, `i=p` or `j=p`, so its support is precisely `E_p`. Dummy third variations give `F_p(l)=0` for every `1<=l<=R`, hence its coefficient vector lies in `ker V_p` and can be uniquely written `a_(p,1)v_(p,1)+a_(p,2)v_(p,2)`. Conversely, any such choices satisfy all old marks (`i<n`) and dummy conditions. The last mark `z_n=∑gamma_p e_p` imposes exactly `H_(i,n)(z_n)=0` and `H_(n,i)(z_n)=0` for `i<n` (the diagonal `H_nn=0` is already included in all `E_p` exclusions). Substituting the coefficient representations gives `K_n(gamma) a=0`. All the steps are reversible, so the annihilator spaces are isomorphic. QED.

## Theorem F033.2 — Generic-mark scaling identity (all n)

For any gamma,

`K_n(gamma) = K_n(ones) * diag(gamma_0 I_2,...,gamma_(n−1) I_2)`.

Therefore

`det K_n(gamma) = (product_(p<n) gamma_p²) * det K_n(ones)`.

If all gamma are nonzero, `rank K_n(gamma)=rank K_n(ones)`. In other words **for this explicit dummy factor system**, full tangent rank is independent of *which* vector `z_n` in generic position is used. Given arbitrary first n independent marked third vectors, a change of basis reduces to the displayed form. Thus, for this explicit candidate, the one fixed choice gamma=ones checks all general-position choices. It is **still open** whether `det K_n(ones)!=0` for every integer n≥3.

## Exact finite evidence

The standalone modular verifier `friedland_C_n_nplus1_residual.py` reconstructs each `V_p` from all exponent/cell data, obtains its exact GF(p) right nullspace by Gauss–Jordan, forms the 2n×2n residual, and checks rank. It uses no precomputed kernels, ranks or floating-point arithmetic. The independent `friedland_C_n_nplus1_original.py` reconstructs the entire original `n*m² × r*(2m+n)` three-factor tangent Jacobian and checks its rank, comparing the actual deficiency with the residual prediction. `friedland_C_n_nplus1_gamma_audit.py` checks the determinant scaling over GF(p) including n=3..17.

Results:
- `K_n(ones)` is **full rank 2n** for n=3,...,17 (15 cases) over GF(1009).
- For n=3,...,17 the same exact integer factors are independently full rank over GF(1013) (15 additional cases): **30 of 30 residue-field checks passed**.
- The **original actual tangent matrix** is full rank in n=3,...,8 (six cases) over GF(1009), e.g. at n=8, 9×9×8 format with r=63, matrix 648×1638, rank 648. These original ranks match `rank(A)=n*m²−2n+rank(K_n)` exactly.
- The gamma determinant formula was checked across n=3,...,17, all 15 cases, including the exact determinants modulo 1009.
- Independently, for n=3,4,5,6 the entire original 3-factor tangent matrix has an explicit algorithmically reconstructed **right inverse B modulo 1009**, whose **all entries** of `A*B=I` were checked: 2,304 + 10,000 + 32,400 + 86,436 = **131,140** exact matrix-product entries. See `friedland_C_n_nplus1_right_inverse.py`.

Each full-rank case is an actual finite mathematical certificate over C, because a nonzero minor modulo p of an integer matrix is nonzero over Q and C. **This does not prove the statement for every n**. The generic all-dimensional argument still needs a symbolic nonzero determinant or a different universal factor construction.

## A tested method that does *not* yet provide a general proof

A tropical / leading-monomial attack was evaluated for `lambda_l=q^l` with q an indeterminate. Using rearrangement to compute the valuation of every generalized-Vandermonde minor and Hungarian matching for the resulting residual determinant, the maximal-weight terms were **not unique** for n=3,...,20. The leading signed matrices in this normalization were singular (e.g. rank 5/6 for n=3, 5/8 for n=4, 6/10 for n=5). Replacing l by l², l³, or sampled strictly increasing weights did not give a unique maximal matching in small cases. **This only defeats a naive single-leading-term proof**, not the actual residual determinant (which is nonzero in the finite audits). Do not infer a counterexample to Friedland from these degeneracies.

## Integration and remaining obligations

This advances F-032 Theorem E, which established only `dim coker <=2n` at `m=n+1`. F033 proves an **exact dimension formula and full-rank equivalence** for an explicit family, as well as general-position invariance. The earlier unconditional `C(n,n)` and `X(n,n)` paper proofs remain valid; this report does not supersede them.

The unresolved core challenge is:

`Prove det K_n(ones) != 0 for every integer n>=3` over Q/C, or produce a counterexample and design a corrected uniform candidate.

Even proving this would close **only the j=1 core seed C(n,n+1)**; F-031 still requires `C(n,n+j)` and `X(n,n+j)` for 2<=j<n, the original Friedland theorem requires other families, and no new Lean-kernel proof has been checked.

**Reference:** F-031 and F-032 in [Friedland shared ledger](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-shared-ledger/diagnostics/FRIEDLAND_SHARED_LEDGER.md), plus the exact original F031 local definition in its research proof. The formal official PR #169348 is unaffected.