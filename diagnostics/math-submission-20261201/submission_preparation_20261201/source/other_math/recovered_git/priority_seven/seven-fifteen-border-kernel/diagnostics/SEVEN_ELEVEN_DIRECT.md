# Direct finite 7×11×11 tangent rank certificate

This branch provides an independently reproducible exact GF(2) calculation supporting the predicted generic complex tensor rank **32** for format 7×11×11.

32 rank-one terms are specified by binary first-axis/second-axis/third-axis factors. The first 25 are the pinned sparse 7×9×9 finite witness from upstream [PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794), extended to 11×11 by padding two zeros in each long factor. Seven extra terms are the explicit new factor words from [the 7×9→7×11 border certificate](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/seven-nine-border-gf2-20261129).

`diagnostics/certify_seven_eleven_full_rank_gf2.py` independently reconstructs all 847×928 GF(2) tangent coefficients from just these 32 factor triples. Exact row elimination gives rank **847**, the full target dimension. This does **not** reuse the earlier 280×303 border inverse or any precomputed inverse.

Since a 847×847 minor is nonzero modulo 2, the corresponding integer determinant is nonzero; hence the complex tangent also has row rank 847. In characteristic zero this gives a 32-term dominant sum map and generic rank at most 32. The dimension-count lower bound gives generic rank at least `ceil(847 / 27)=32`. This is a reproducible mathematical finite certificate.

**Limits:** This repository branch contains a Python exact-arithmetic verification, **not a Lean kernel-accepted proof of the full finite target yet**, and not a proof of Friedland's conjecture for arbitrary tensor formats. A formal proof should connect these exact factors and rank computation to the original Lean statement without changing the target; the earlier 7×9 component has five independently accepted leaf proofs.
