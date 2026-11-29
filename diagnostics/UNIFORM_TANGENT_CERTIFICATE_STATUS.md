# Uniform finite-field certificate → original Friedland rank: current status

## New formal targets

[UniformTangentCertificate.lean](./UniformTangentCertificate.lean) defines the
literal integer tangent Jacobian for arbitrary tensor dimensions `a×b×c`
and arbitrary number `r` of rank-one summands, indexed by
`Fin a × Fin b × Fin c` and `Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))`.

It proposes four general mathematical implications:

1. `bounded_of_modular_right_inverse`: if the literal tangent
   has an integral right inverse modulo prime `p`, produce a finite-grid
   witness with factor coordinates below `2abc+1`.
2. `generic_rank_of_modular_right_inverse`: if in addition
   `r=ceil(abc/(a+b+c-2))`, conclude exactly the original
   `Arxiv.«0805.3777».IsGenericRank [a,b,c] r`.
3. `bounded_of_modular_surjectivity`: the same bounded witness follows
   from *surjectivity* of the modular tangent map, with no dense inverse
   explicitly supplied; the inverse is chosen as a mathematical witness.
4. `generic_rank_of_modular_surjectivity`: the resulting complete
   exact generic-rank certificate at the predicted rank.

## Proof dependencies

* [Accepted generic modular→complex theorem](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46156736987):
  `OMA.ModPrimeCertificate.complex_surjective_of_mod_prime_right_inverse`.
* Published parent theorem
  `CriticalReduction.bounded_of_witness` turns a complex tangent
  spanning configuration into the integer-grid existential.
* Published `R1.generic_of_bounded` proves exactly `IsGenericRank`
  from such a finite bounded witness at the dimension-count ceiling.
* The matrix-to-tangent-action conversion repeats the same symbolic
  argument checked for the 7×9×9 reduction in
  [upstream PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794),
  but quantifies over **all** a,b,c,r.

The concrete GF(p) witness factors and the surjectivity proof are
explicit inputs. Nothing in the statements asserts that they exist
for arbitrary dimensions. Thus these bridge theorems are not a proof of
the general conjecture by themselves.

## Current verification

The Lean file and
[CI checker](../.github/workflows/verify-friedland-uniform-modp-to-rank.yml)
have been committed to this research branch. The CI pins the original
parent R1 file by its Git blob SHA and checks each theorem's axiom
report against the standard `propext, Classical.choice, Quot.sound`
allowlist. **No completed CI execution of the new theorems has been
observed**, so kernel acceptance is not asserted.

## Further work

Once the bridge itself passes Lean, apply it to verified finite
certificates, especially larger a and strict rectangular formats.
The independent exact all-a square-tail statement at
[GenericSquareTail.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-generic-square-tail-20261129/diagnostics/GenericSquareTail.lean)
is conditional on two finite base/border seed pairs for each a≥4;
it does not supply these infinitely many seeds. A genuinely uniform
construction or a new global geometric argument is still needed.

Upstream proof-target validity and absence of `sorryAx` are mandatory
before either theorem is called formally accepted.
