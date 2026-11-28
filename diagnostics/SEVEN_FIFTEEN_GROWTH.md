# 7×15 → 7×17 growth certificate, and conditional odd-square family

The stand-alone `diagnostics/certify_seven_fifteen_to_seventeen_growth.py` contains all literal factor data for (i) a 45-summand 7×15×15 base and (ii) seven extra rank-one points extending to 17×17. It reconstructs from these arrays:

* **Border Jacobian:** 448 target rows, 467 available derivative columns, full exact rank 448 modulo 2. The columns consist of 7×41 new-factor tangent variations and 45×4 base-factor cross variations.
* **Entire 7×17×17 Jacobian:** 2023 output rows and 52×41=2132 derivative columns, full exact rank 2023 modulo 2. This independently certifies generic rank 52 mathematically for that **single finite format**.
* The dimension-count ceiling for all odd m from 15 through 83 is `ceil(7 m²/(2m+5)) = 45 + 7*(m-15)/2`. The script checks all 35 values, including m=83; at m=85 the ceiling drops one below this upper bound.

## Conditional extension, relying on the existing Lean growth lemma

The upstream reduction `SixSliceTensor.grow` proves:
`Spans a d d base → Border a d h base extra → Cross a h extra → Spans a (d+h*t) (d+h*t) (base+extra*t)`.

The independent all-a Cross proof is in [fork PR #5](https://github.com/miracleyacchi-lab/open-math-agents/pull/5). Once the two explicit GF(2) certificates above are converted into the *exact* private `Spans 7 15 15 45` and `Border 7 15 2 45 7` obligations, this yields `Spans 7 (15+2t) (15+2t) (45+7t)` for all natural t. For 0≤t≤34 this is dimension-sharp and proves the expected generic rank for **35** finite formats (15,17,...,83); beyond 83 it remains only an upper bound.

**Status:** Both matrices are independently verified in exact arithmetic. Their bridge to `Spans`/`Border` and the full induction has NOT been Lean kernel-accepted, and Friedland's general conjecture remains unproved. Finite-field tests alone must not be mistaken for official proof-checker acceptance.
