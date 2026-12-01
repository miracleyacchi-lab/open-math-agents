# Recovered Friedland auxiliary lemmas: verified submission unit

Prepared 2026-12-01. Five Lean modules containing ten theorems have passed a fresh build and an individual theorem axiom audit. This unit recovers useful completed components from earlier research. It does not claim a proof of Friedland's conjecture, the uniform marked tangent theorem, or all of the grid-family constructions in the accompanying papers.

## Verified components and their exact scope

| Module | Proven result | Remaining connection |
|---|---|---|
| `UniformMarkPerturbation.lean` | A finite complex polynomial matrix that is injective at parameter zero is injective at some nonzero parameter. | Construction of the derivative/stacked polynomial matrix used by the marked-tangent paper, and its identification with the actual tangent map. |
| `UniformOddPairThree.lean` | An explicit integer `12×12` coefficient matrix has an integer right inverse; its complex specialization is surjective. | General long-axis block sums, coordinate reindexing, the cross sector, and simultaneous specialization needed for arbitrary odd widths. |
| `PrimeGridCoverage.lean` | Every `a≥5` lies in the `6+4t` family or in `p+2+pt` for an odd prime `p`; the dimension balance and an abstract covering implication are also proved. | Geometric witnesses for all of the prime families remain premises of the covering implication. |
| `UniformGridBlockSurjectivity.lean` | A surjective base map and a surjective increment map yield a surjective product map with any finite number of increment copies. | The actual tensor Jacobian has not been identified with this abstract product map. |
| `GridFamilyArithmetic.lean` | The balanced-grid ceiling identity, including the `d=7` and `d=11` formulas extracted from two recovered templates. | The templates' `family_spans` and `family_bounded` statements require geometric witnesses and bridges that are not included here. |

### Nonzero specialization

`OMA.UniformMarkPerturbation.nonzero_specialization` concerns a matrix

\[
M\in\operatorname{Mat}_{I\times J}(\mathbb C[t])
\]

with finite index types. It assumes that `M(0).mulVec` is injective and proves that `M(t).mulVec` is injective for some `t≠0`. The proof produces a nonzero determinant polynomial from a right inverse of the transposed specialization, then avoids its roots together with zero.

The earlier paper's perturbation principle begins instead with a map that can have a kernel at zero and uses a derivative to remove that kernel. Applying this verified specialization lemma to that setting still requires constructing the stacked polynomial map and proving its value at zero and its kernel identity. Those steps are not silently included in this theorem.

### The fixed pair-pair gadget

The matrix in `UniformOddPairThree.lean` is the actual coefficient matrix of the recorded `2×2×3` arm gadget, with rows ordered by `(k,i,j)` and columns by `(U-arm,i)` followed by `(V-arm,j)`. The recovered integer tables are unchanged. The theorem proves the exact equality `A*B=1` over the integers with `decide +kernel`, then derives complex surjectivity.

The accepted statement is the right-inverse identity. The paper's independent numerical report that the determinant is exactly `+1` is not an additional theorem declaration in this unit. The finite gadget also does not by itself establish the infinite odd-width construction.

### Arithmetic extracted from incomplete templates

The recovered `GridD7Family.lean.in` and `GridD11Family.lean.in` reference external `D7Base`, `D7Increment`, `D11Base`, `D11Increment`, `SixSliceTensor.Grid`, and `CriticalReduction` constructions. These templates were not represented as complete verified files.

Their independent arithmetic conclusions have been extracted into `OMA.RecoveredGridArithmetic`. The general lemma states that, for natural numbers `a,d,g` with `a,d>0`,

\[
a+2dg=ad^2+2
\quad\Longrightarrow\quad
\left\lceil\frac{a(dg)^2}{a+2dg-2}\right\rceil=g^2.
\]

Specialization gives the recorded `d=7`, `a=9+7t`, `g=31+24t` and `d=11`, `a=13+11t`, `g=71+60t` identities. These are exact arithmetic statements, with no span or rank conclusion attached.

## Source preservation and changes

The recovered originals under `source/other_math/` were not changed. The four copied `.lean` files retain their mathematical theorem statements. Imports were narrowed and automatic implicit variables were disabled. The only theorem-proof adjustment was to express the 144 coordinate checks of the `12×12` matrix as one quantifier over `Fin 12 × Fin 12`, avoiding a nested decidability-instance synthesis failure while retaining kernel evaluation.

[SOURCE_MAP.json](SOURCE_MAP.json) records recovered source hashes, available Git blob identities, final verified source hashes, and the exact changes. The three recovered grid `.lean` files and both `.lean.in` sources match their recovery manifest. The library-recovered polynomial source matches its pre-edit snapshot hash.

The original papers' broader claims and limitations are retained as research provenance. The status improvement established here is local kernel acceptance of the listed ten theorem declarations.

## Verification

- Lean `4.33.1`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Fresh sequential rebuild with `-j1 -DwarningAsError=true`.
- All five modules exited with code zero.
- All ten theorem declarations were audited individually.
- Every theorem's axioms are contained in `{propext, Classical.choice, Quot.sound}`.
- No proof placeholders, added axioms, or native-decision oracle are used.

The immutable successful record is [verification.json](verification/20261201T020925Z/verification.json), with [AxiomAudit.log](verification/20261201T020925Z/AxiomAudit.log) and complete per-module compiler logs in the same directory. Earlier failed runs record intermediate compilation fixes and are not acceptance records for the final sources.

Reproduce the accepted build with:

```bash
python3 verify.py --mathlib /path/to/mathlib --lean-bin /path/to/lean-4.33.1-linux/bin
```

The script validates both pins, uses a new build directory, records the source hashes and compiler output, and audits all ten theorem declarations. Local kernel acceptance is established; official repository CI acceptance is not claimed.

## Submission boundary

These results are suitable as supporting formal lemmas. A submission must preserve the distinctions above: an arithmetic covering implication with geometric premises is not a proof that those premises hold, and one exact matrix gadget is not an all-width or all-rectangle theorem. The general Friedland problem remains open in this submission unit.
