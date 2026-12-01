# Friedland: a uniform marked-pencil dimension barrier and a cross-block shared-mark route

2026-12-02 JST. Scope: exact mathematical **obstruction for one particular local method**, exact modular **finite certificates** for a cross-block alternative, and a **conditional** Schur-complement reduction. NOT an all-parameter proof and NOT Lean-kernel accepted. This is not a counterexample to Friedland's conjecture.

## 1. A new infinite family of currently open obligations

For any integers `n>=3`, `t>=1`, and `2<=s<=n-1`, put

```
a=n+1,
b=n*t+s+1,
h=(n-1)*t+s-1,
c=n*h,
q=n-s,
r=(n+1)*h+q,
D=a+b+c-2=n*n*t+(n+1)*s.
```

Then `3<=a<=b<=c<=(a-1)(b-1)` and `r=ceil(abc/D)`. To prove the rank formula, note `r0=(n+1)*h` satisfies `r0*D-abc=-(n+1)*h*q`. Also `D-(n+1)*h=t+n+1>0` and `0<q*(t+n+1)<D` (verify using `t>=1`, `s>=2`, `n>=s+1`); thus `q-1 < (n+1)*h*q/D < q`. Therefore adding exactly `q` terms, not fewer, is necessary by dimension count. An equivalent direct verification is `0 <=rD-abc<D` and `(r-1)D<abc`.

For example `(n,t,s)=(4,1,2)` gives `(a,b,c)=(5,7,16)`, `r=22`; `(5,2,2)` gives `(6,13,45)`, `r=57`. Here the deficit `q=n-s` can be arbitrarily large.

## 2. Rigorous obstruction to the previous disjoint local marked construction

Consider a single local third-axis block of dimension `n` and exactly `m=n+1` rank-one points with **possibly nonzero** third factors. Take the other `r-m` points with zero third factor. In a tangent space at a nonzero rank-one triple, scaling gives two independent linear relations among the `(a+b+n)` variation columns; hence the contribution has dimension <=`a+b+n-2`. Each other zero-third point has only up to `n` effective third-factor variation columns. Consequently the local map has rank at most

```
m*(a+b+n-2)+(r-m)*n = n*r + m*(a+b-2).
```

For the parameter family above,

```
n*(ab-r)-m*(a+b-2) = n-s = q >0.
```

Thus this restricted local Jacobian is deficient by **at least q** dimensions, even if all remaining factor coordinates are chosen optimally. This is a proof for every integer `n,t,s` in the stated range, not a finite computational observation.

If third-coordinate space is divided into `h` independent `n`-dimensional blocks and each block has its own `m` distinct marked points while all other points have zero third factor there, one obtains a global deficiency of at least `h*q`. Furthermore the total term count `r=m*h+q`, and `q<h`, so there are not enough extra labels to give **one different additional mark to every block**. This establishes the failure of the *particular disjoint marking and direct gluing template*. It says nothing against the actual Friedland generic-rank conjecture.

## 3. Cross-block sharing: exact finite-field experiments

Retain the `m*h` grouped marked points (each has third factor supported only on its own n-coordinate group), but add exactly the `q=n-s` remaining points with **third factors supported in all h third-coordinate groups**. Select first and second factor entries deterministically from nonzero residues of GF(101), and the q shared third factors from nonzero residues, seed `20261202`. Build the original, full `abc` by `r(a+b+c)` tangent Jacobian with the three actual rank-one partial derivatives. Compare the same factors with shared third factors all zero.

All **12 configurations** with `n=3..5`, `t=1..2`, `s=2..n-1` have full rank with sharing and a deficit of exactly `h*q` without it. Representative examples:

| (a,b,c) | r | zero-shared rank / rows | sharing rank / rows |
|---|---:|---:|---:|
| (4,6,9) | 13 | 213/216 | 216/216 |
| (5,7,16) | 22 | 552/560 | 560/560 |
| (6,8,25) | 33 | 1185/1200 | 1200/1200 |
| (6,13,45) | 57 | 3483/3510 | 3510/3510 |
| (6,15,55) | 67 | 4939/4950 | 4950/4950 |

An independent GF(103) run reproduced full rank in 7 selected formats. For `(a,b,c)=(5,7,16)`, another algorithm using the NumPy Gauss-Jordan modular reduction independently reproduced full rank 560/560 over GF(103). All rank calculations use **exact integers modulo primes**, no floating-point rank thresholds.

## 4. Exact general linear-algebra reduction to a small residual matrix

For any fixed x/y factors and grouped marked z factors, let `A0` contain **all** third-factor variation columns of all r points together with first-/second-factor variation columns of the `m*h` original grouped marks. The shared q points have third factor set to zero in A0, so their first-/second-factor derivative columns are zero. Changing only their third factors to a collection `zeta` leaves every column of `A0` unchanged; the entire change of the tangent map consists of the `q(a+b)` extra first-/second-factor columns `C(zeta)`.

Let `N=abc`, and let `L` be any full-row-rank left-nullspace matrix of `A0`, so `L A0=0` and its row count equals `N-rank(A0)`. Then the elementary quotient-rank identity gives

```
rank([A0 C(zeta)]) = rank(A0) + rank(L C(zeta)).
```

If `rank(A0)=N-h*q` (verified in the finite cases above; not proved for all n,t,s), full tangent rank is **equivalent** to full row rank of an `h*q` by `q(a+b)` residual matrix. Each shared rank-one point has two Euler scaling relations, so at most `a+b-2` effective derivative columns; there are enough parameters because `h<a+b-2`.

In fresh exact GF(101) tests, the residual ranks were:

- `(4,6,9)`: `3x10`, rank 3;
- `(5,7,16)`: `8x24`, rank 8;
- `(5,8,20)`: `5x13`, rank 5;
- `(6,8,25)`: `15x42`, rank 15.

This turns the potentially large all-dimensional determinant task into a **small but still unproved generic residual-rank condition**. Proving `rank(A0)=N-h*q` and `rank(L C(zeta))=h*q` for all n,t,s is the precise next step, most naturally using Gale duality, a Cauchy/Vandermonde residual matrix, or a matroid transversal criterion. The finite tests do not prove this universal nonvanishing.

## Reproduction and verification levels

- `python3 friedland_multi_residue_rank_budget_audit.py`: 22,230 exact integer parameter/rank/obstruction checks (n<=40,t<=30), plus the algebraic identities above.
- `python3 friedland_multi_residue_shared_marks_experiment.py --max-n 5 --max-t 2`: 12 exact full original GF(101) tangent tests with and without sharing.
- `python3 friedland_multi_residue_schur_residual.py`: four exact GF(101) projected residual-rank and independent-pivot audits.
- `python3 friedland_multi_residue_shared_marks_experiment_gf103.py`: seven GF(103) checks and independent dense Gauss–Jordan for (5,7,16).
- All performed in the current ChatGPT working environment with NumPy 2.3.5 and Numba 0.65.1 for faster **integer** arithmetic, not an official Lean check.

**Status:** infinite local dimension obstruction proved; finite shared-mark success shown; **the universal shared-mark existence theorem and the original Friedland conjecture remain open**.