# F-029: Exact larger-parameter regression of the deterministic F-028 formula

2026-12-02 JST. Finite modular certificates (**C**), NOT a proof for all n,t,s or official Lean acceptance.

## Exact scope
The explicit factor recipe is unchanged from [F-028](F028_EXPLICIT_SHARED_MARK_CANDIDATE_20261202.md): for n>=3, t>=1, 2<=s<=n-1, let a=n+1, b=nt+s+1, h=(n-1)t+s-1, c=nh, q=n-s, r=(n+1)h+q. Old grouped marks u=(n+1)g+i have cyclic-three-sparse first factor with coefficients 1,lambda,lambda², polynomial-evaluation second factor (1,lambda,...), and block-local third factor. The q additional shared marks have first factor (1,2,...,a), second factor (1,lambda,...), and third factor ((k+1)^(v+1))_k. lambda=u+1. No randomness, fitting, or modified coefficients.

The independently reconstructed **original 3-axis tangent Jacobian** was reduced by exact GF(p) Gaussian elimination in each of the following **12 additional formats**, rather than inferring from the older smaller-parameter 19 checks. All new widths t>=3 or larger n were previously untested.

| (n,t,s) | (a,b,c) | r | Exact matrix row rank / #rows | GF(p) |
|---|---|---:|---:|---:|
| 3,3,2 | 4×12×21 | 29 | 1008 | 101 |
| 3,4,2 | 4×15×27 | 37 | 1620 | 103 |
| 3,5,2 | 4×18×33 | 45 | 2376 | 1009 |
| 4,3,2 | 5×15×40 | 52 | 3000 | 101 |
| 4,3,3 | 5×16×44 | 56 | 3520 | 103 |
| 5,3,2 | 6×18×65 | 81 | 7020 | 101 |
| 5,3,3 | 6×19×70 | 86 | 7980 | 103 |
| 5,3,4 | 6×20×75 | 91 | 9000 | 1009 |
| 6,2,2 | 7×15×66 | 81 | 6930 | 1009 |
| 6,2,4 | 7×17×78 | 93 | 9282 | 101 |
| 7,1,5 | 8×13×70 | 82 | 7280 | 103 |
| 8,1,2 | 9×11×64 | 78 | 6336 | 1009 |

For each row the Jacobian has r(a+b+c) columns; the row rank reported is exactly abc. Full rank mod p gives a nonzero integer maximal minor and hence a mathematically valid **individual finite-format** complex tangent witness. All source factor vectors are explicit over Z; their raw coordinates can be larger than Lean's Fin(2abc+1) bound, so conversion to the bounded formal statement requires the existing nonzero-polynomial grid lemma rather than direct use of those raw coordinates.

## Reproduction
The conversation's attached cumulative research archive V6 includes:
- `friedland_F028_standalone_exact.py`: independent standalone implementation of all factors, actual 3-factor derivative matrix, and exact modular row elimination, with only numpy + numba dependencies.
- `friedland_shared_marks_explicit_extended_t_check.py`, `friedland_shared_marks_explicit_extended_t_results.json`, `friedland_shared_marks_explicit_extended_t_audit.log`: first 8 rows.
- `friedland_shared_marks_explicit_larger_n_check.py`, `friedland_shared_marks_explicit_larger_n_results.json`, `friedland_shared_marks_explicit_larger_n_audit.log`: last 4 rows.
- Original [F-028 report](F028_EXPLICIT_SHARED_MARK_CANDIDATE_20261202.md), 5×7×16 exact A B=I₅₆₀ certificate, previous field checks.

To reproduce a case, run `python friedland_F028_standalone_exact.py N T S PRIME` after `pip install numpy numba`, e.g. `python friedland_F028_standalone_exact.py 6 2 2 1009`. Full row rank yields `F028_ONE_FINITE_EXACT_TANGENT_CERTIFICATE_VERIFIED`.

## Limits
The new 12 checks extend F-028 from 19 to **31 unique exact full-rank finite instances** (do not count earlier field repeats as unique formats). They do NOT prove nonvanishing of a single Jacobian minor uniformly for every n,t,s, and do NOT close any all-dimensional Friedland step or upstream PR. A universal symbolic nonzero-minor proof, or a counterexample to the explicit formula followed by a repair, remains the research target. No new Lean/lake run was performed.