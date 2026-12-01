# Friedland H2: first dimension 4 (paper proof and reproducible certificates)

Original proof target: `Arxiv.0805.3777.isGenericRank_of_le_critical`.
Upstream reduction: https://github.com/lefttosolve2/open-math-agents/pull/169348

**Conclusion (paper proof):** for every integer `m >= 3`, `2m-1` tangent
spaces to rank-one tensors in `C^4 ⊗ C^m ⊗ C^m` span the entire space,
and a witnessing configuration exists with each coordinate in
`{0,...,8m^2}`. This discharges the `a=4` subfamily of PR #169348's
H2 **mathematically**, but is **not** a kernel-accepted Lean proof.

Previously completed: a=3, even m (paper proof), with a separate
finite-block construction. Still open in this square-format reduction:
first coordinate a>=8; and independently the seven-slice H1.

## Contents

- `THEOREM.md`: complete inductive proof, explicit 4×3×3 base witness,
  nonempty Zariski-open invariant, quotient filling, finite-grid bound.
- `verify_a4_base.py`: standard-library independent finite-field proof
  of the explicit base 36×36 minor (residue 24 mod 101).
- `verify_integer_minor.py`: independent SymPy *integer* computation of
  the same determinant; value `-25624958282852047257600000`.
- `verify_step.py`: standard-library finite-field check of base normals
  rank 2, 3→4 lift full rank 64, and explicit projected open-property
  witnesses for m=2,...,10. Not a substitute for the symbolic induction.
- `a4_induction_experiment.py`: optional NumPy reproduction and sample
  experiments for a specialized induction step.
- `verification.json`: independently checked output and scopes.

## Reproduction

```bash
python verify_a4_base.py
python verify_step.py
python verify_integer_minor.py   # requires sympy
sha256sum -c SHA256SUMS
```

## Verification taxonomy

- **C / exact integer:** base matrix integer minor, independent finite
  field determinant and one-instance lifting tests.
- **M / mathematical proof:** all-width induction + existence of bounded
  integer coordinates; see THEOREM.md.
- **O / not yet complete:** formal Lean integration, PR #169348 H2 as a
  whole (a>=8), the seven-slice H1, original Friedland conjecture.

Do not count the two submitted reduction PRs as having been merged or
accepted by upstream CI without separate evidence. The mathematics for
`a<=4` was already known in the literature; this proof specifically
packages a bounded integer witness for the current formal reduction.
