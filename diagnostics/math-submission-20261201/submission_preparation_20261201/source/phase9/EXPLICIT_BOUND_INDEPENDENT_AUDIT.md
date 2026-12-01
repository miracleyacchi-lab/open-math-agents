# Current independent audit of the explicit bound

The conditional explicit bound is now fully Lean checked from actual
ExactData and the original integer n. The current detailed semantic review
is `FINITE_BOUND_SEMANTIC_AUDIT.md`, and the independently checked source
bridges are reviewed in `TASK3_BRIDGES_AUDIT.md`.

The complete integrated run is recorded in `verification.json`: 50 sources,
200 distinct audited declarations, standard axioms only. The final main
statements are `ExactData.explicit_max_bound` and
`UnitaryNormalization.upstream_bounded_complexity_exponents`.

The earlier paper-level audit is preserved without alteration as
`PRIOR_PHASE6_EXPLICIT_BOUND_INDEPENDENT_AUDIT.md`. Its historical status
statement about pending formalization is superseded by this continuation.

The hypotheses bounding actual total leaves and actual internal M!=2
exceptions remain explicit. Original H2 is still unproved.
