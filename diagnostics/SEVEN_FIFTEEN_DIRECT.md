# Direct 7×15×15 GF(2) finite tangent certificate (45 summands)

A new set of **45 explicit binary factor triples** was found by a deterministic search over GF(2), followed by two single-bit changes. The actual proposed factors are fixed and literal in `diagnostics/certify_seven_fifteen_full_rank_gf2.py`; checking requires **no random search or external data**.

The exact script constructs the full 1575×1665 tangent Jacobian over GF(2), using 7 x 15 x 15 output coordinates and 45*(7+15+15) derivative columns. GF(2) row elimination confirms full row rank **1575**, thus an odd 1575×1575 minor. By lifting this integer minor to ℂ, the complex tangent Jacobian is surjective at these 45 rank-one points.

The 45-term rank-one decomposition map therefore has dominant image in ℂ^(7×15×15). The predicted generic rank is `ceil(1575/(7+15+15-2))=ceil(1575/35)=45`, and dimension counting shows it cannot be smaller. This certifies the single **7×15×15** finite format mathematically, subject to independently verifying the literal computation.

This witness is **not** an iteration of the 7×9→7×11 border construction; it is a new global factor assignment, which matters because the step from 7×13 at rank 39 to 7×15 at rank 45 adds only six summands. The old width-two `Cross(7,2,e)` recurrence requires e≥7, so it cannot by itself prove this exact one-step increase.

**Formal status:** an exact finite-field computational certificate is provided. A complete, upstream-accepted Lean proof of this new finite target and, separately, the entire infinite Friedland conjecture have **not** been obtained. No source file is claimed accepted by the Lean kernel.
