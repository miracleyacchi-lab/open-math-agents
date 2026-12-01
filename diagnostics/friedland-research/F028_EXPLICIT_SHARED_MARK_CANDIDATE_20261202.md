# Deterministic sparse/Vandermonde tangent certificates across Friedland multi-remainder formats

2026-12-02 JST. **Finite exact certificates and an explicit all-parameter candidate formula, NOT an all-parameter nondefectivity proof and NOT Lean accepted.** The original Friedland conjecture is open. This follows earlier F-026 (local dimension obstruction and shared marks) and F-027 (one-shared-mark Hall–Rado reduction).

## The family and the exact candidate

For integers `n>=3, t>=1, 2<=s<=n-1` define

```
a=n+1, b=n*t+s+1, h=(n-1)*t+s-1,
c=n*h, q=n-s, r=a*h+q.
```

The exact expected rank is `r=ceil(abc/(a+b+c-2))`; indeed with `D=a+b+c-2`, `r*D-abc=q*(t+n+1)` and `0<q*(t+n+1)<D`. Thus it is enough to produce `r` tangent-spanning rank-one factor triples, but this has **not** been proved for all n,t,s.

Index terms by `u=0,...,r-1`, put `lambda_u=u+1`. Write first-mode standard basis `e_i` with cyclic indices mod `a`, second-mode polynomial basis `f_0,...,f_(b-1)`, third-mode basis `g_0,...,g_(c-1)`. Define **every** factor by the following formulas (integer powers, no randomness):

* For `0<=u<a*h`, write `u=a*G+i` with `0<=i<a`, `0<=G<h` and set
  ```
  x_u = e_i + lambda_u*e_(i+1 mod a) + lambda_u^2*e_(i+2 mod a),
  y_u = sum_(j=0)^(b-1) lambda_u^j*f_j,
  z_u = g_(G*n+i)                         if i<n,
      = sum_(k=0)^(n-1) g_(G*n+k)          if i=n.
  ```
* For the remaining `q` shared terms `u=a*h+v` with `0<=v<q`, set
  ```
  x_u = sum_(i=0)^(a-1) (i+1)*e_i,
  y_u = sum_(j=0)^(b-1) lambda_u^j*f_j,
  z_u = sum_(k=0)^(c-1) (k+1)^(v+1)*g_k.
  ```

The factor triples are **explicit over the integers**, require no random search, and are perfectly well-defined for every n,t,s. The open question is whether their original full tangent Jacobian always has rank abc over Q/C. Large powers may exceed the original Lean bounded integer grid, so if a universal complex proof is obtained, use the nonzero-determinant finite-grid specialization theorem to obtain bounded `Fin(2abc+1)` coordinates rather than treating these raw integers as already admissible.

## Exact independent finite validations

`friedland_shared_marks_fully_explicit_probe.py` constructs the original 3-factor tangent Jacobian, with the three derivative sets for each term, and applies **exact GF(101)** row elimination using 64-bit integers. The **same deterministic formula** with shared z powers (no random factors) passed all **19** tested shapes:

- every `n=3,4,5`, `t=1,2`, and `2<=s<=n-1`: 12 cases;
- `n=6,t=1,s=2,3,4,5`: four cases;
- `n=7,t=1,s=2,3,4`: three cases.

The largest tested original tensor is `(a,b,c)=(8,12,63)`, with **6048 output rows**, all independent. The written output is `friedland_shared_marks_explicit_general_recipe_audit.log`.

The *same explicit integer factors* were separately reduced over GF(103) for five cases and GF(1009) for two cases, all full row rank. These 7 cross-characteristic comparisons are recorded in `friedland_shared_marks_explicit_multifield_audit.log`.

For the fixed example `(n,t,s)=(4,1,2)`, i.e. `(a,b,c)=(5,7,16), r=22`, the script `friedland_shared_marks_explicit_5_7_16_right_inverse.py` builds the **560×616** GF(101) tangent matrix using the formula above, constructs an explicit **616×560** right inverse by exact modular Gauss–Jordan elimination, and verifies **all 560² = 313,600 entries of A*B=I_560** by integer matrix multiplication. The canonical compact JSON of the 22 reduced factor triples has SHA-256 `8fb4de6fae4147f1b85778733011541f0e8f5eaab0418ec3866d703a70979ad4` as printed by the script. This proves that **one finite format** has the predicted complex generic rank. It is not a universal theorem.

## Why this candidate is analytically promising, but not yet a proof

The second factor `y_u` is a polynomial evaluation vector, and the old first factors use only **three cyclic basis vectors**. A covector on the first/second tensor product can therefore be identified with an `a`-vector of polynomials `P_i(T)` of degree `<b`, under which each rank-one pair `x_u tensor y_u` imposes a sparse evaluation constraint of the form

```
P_i(lambda_u) + lambda_u P_(i+1)(lambda_u)
                 + lambda_u^2 P_(i+2)(lambda_u) = 0
```

for old grouped terms. This is a concrete route to exact polynomial interpolation, Cauchy/Vandermonde determinants and the Hall–Rado rank conditions. It does **not** establish independence of all the required derivative rows for arbitrary n,t,s.

As controls, forcing **both** axes onto a single ordinary rational normal curve or onto independent single-parameter Vandermonde curves caused finite rank deficiencies, even with shared marks. Restricting the first-mode factors to an unperturbed coordinate star also failed. The three-sparse cyclic form was much more successful. These unsuccessful restrictions are *failures of special coefficient choices*, not counterexamples to Friedland.

### Remaining tasks

1. Prove the original Jacobian for the explicit recipe has a nonzero `abc×abc` minor for **every** integer n,t,s, or find a counterexample and repair the recipe. A finite modulus screen alone is not sufficient.
2. If the general recipe fails, retain the exact F-026 shared-mark residual reduction and prove its residual map is generically onto, especially the F-027 Hall–Rado one-mark case.
3. Transfer any genuinely proved all-parameter mathematical statement to the exact original Lean target and check official axioms; no claim of Lean acceptance or full conjecture solution is made.