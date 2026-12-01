# Recovered rectangular-grid and circuit lemmas

Four small proof modules, containing **15 individually audited public
theorems**, passed a fresh kernel check on Lean 4.33.1 with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
The accepted record is
[verification/20261201T025745Z/verification.json](verification/20261201T025745Z/verification.json).
All four compiler exits and the separate audit exit are zero. The audit finds
only subsets of `propext`, `Classical.choice`, and `Quot.sound`.

This package checks the stated algebraic constructions and conditional
lemmas. It does not complete the general Friedland rank theorem or the
geometric connections described in the source manuscripts. The local result
also does not claim official repository CI acceptance.

## Exact formal scope

| Module and namespace | Public theorems | What is checked |
|---|---:|---|
| `RectangularGridArms`, `OMA.RectangularGridArms` | 5 | Explicit rectangular arm decompositions, a two-coordinate base, transposition, and direct-sum assembly. |
| `CombinedArmCircuits`, `OMA.CombinedArmCircuits` | 4 | Conditional arm correction, an explicit complement-sum inverse, and two integer identities/inequalities. |
| `DeficitTwoVandermonde`, `OMA.DeficitTwoVandermonde` | 4 | Conditional dual vanishing, even/odd group-sum arguments, and the exact square-band integer inequality. |
| `MixedPencilElementary`, `FriedlandMixed` | 2 | A singleton matrix decomposition and a finite arithmetic exclusion leaving three candidate widths. |

### Rectangular arm decompositions

`ArmSpan p q b c a z` means that every complex tensor `T i j k` admits
coefficients `u`, `v`, and `w` such that

\[
T_{ijk}=\sum_t u_{ti}b_{tj}c_{tk}
       +\sum_t a_{ti}v_{tj}z_{tk}+p_iq_jw_k.
\]

The finite arm index sets and all fixed vectors are part of the definition.
`armSpan_sum` assembles two such decompositions over disjoint long-coordinate
sets, using the same short-axis centre vectors `p,q`. `transpose` exchanges
the two short axes and their arm families.

`extreme (d e)` constructs the fixed vectors and solves every tensor on
`Fin d × Fin e × Fin e`. It requires `d≠0`, uses off-diagonal pairs from
`Fin e × Fin e` for one arm family and the nonzero indices of `Fin d` for
the other, and permits `e=0`. Thus the indexing sets correspond to
`e(e−1)` and `d−1` arms. The theorem is an explicit arbitrary-parameter
construction, not an enumeration of finite examples.

`base (d e)` requires `d,e≠0` and constructs an `ArmSpan` on
`Fin d × Fin e × Fin 2` with all-one centre vectors and the displayed
binary fixed vectors. `base_centre` proves that the distinguished entries
of the two long-vector lists agree. These five statements do not include
the unfinished `RectangularGridGlue.lean.in` connection to the original
rank/Jacobian formalization.

### Conditional circuit lemmas

`arm_correction` assumes two precise omitted-index solvability properties
`hz` and `hx`, and then constructs a correction whose complement sums all
vanish. Constructing concrete bases satisfying those hypotheses is a
separate obligation. `complement_reconstruction` assumes
`d * ((Fintype.card I : ℂ) - 1) = 1` and proves the displayed inverse
formula for the complement-sum matrix `J−I`.

`arm_saving_count` is an integer polynomial identity. `capacity_iff` assumes
integers satisfying `r=ab−a−b−k`, `a+b+k=(k+2)N`, and `0<k+2`, and proves

\[
abc\le r(a+b+c-2)\quad\Longleftrightarrow\quad r\le N(r-c).
\]

`circuit_dual_zero` assumes nonzero coordinate weights, injectivity of the
evaluated two-coefficient-per-label map, a representation of each weighted
vector by its two fixed vectors, and a zero sum. It concludes that every
vector vanishes. In particular, the evaluated-basis injectivity is a
hypothesis; this file does not derive it from a concrete Vandermonde
construction. `odd_group_sums` similarly retains the explicit separation
hypothesis on its final vector. `even_group_sums` is an elementary abelian
group cancellation lemma.

`square_band_iff` proves, for integers `a,c` with `a≥4`,

\[
a^2c\le(a^2-2a)(2a+c-2)
\quad\Longleftrightarrow\quad c\le(a-1)(a-2).
\]

Its connection to a natural-number ceiling formula and to an actual tangent
construction is not part of this module.

### The two independent mixed-pencil statements

`singleton_sum` constructs coordinate vectors covering the first `n` rows
and columns of a complex matrix of shape `(n+d)×(n+e)`; coordinate products
cover the remaining `d×e` rectangle. It permits all natural `n,d,e`, including
zero, and gives an explicit decomposition for every matrix.

`h3_candidates` retains the original exact arithmetic premises: `6≤b<16`,
`¬3∣b`, the stated minimum/floor expression differs from `b+2`, and the
stated existing-capacity condition fails. It proves `b=11 ∨ b=13 ∨ b=14`.
The implication excludes all other widths; it is not itself an equivalence
or a certificate for any of the three tensor-rank equalities.

The original `MixedPencilBlocks.lean` also contains `variable_blocks`, which
depends on the actual R3 module and its common-surjectivity theorem. That
statement is deliberately absent from this independent extraction and has
not been verified here. No private-scope suffix or R3 dependency closure was
compiled for this package.

## Provenance and changes

[SOURCE_MAP.json](SOURCE_MAP.json) records the original commits, Git blobs,
source hashes, output hashes, and exact theorem names. All four original
files remain byte-identical in the recovered source tree. All **15 public
statement headers are exactly preserved**, checked against those originals.

The copies use narrow imports and disable both implicit-variable modes.
`RectangularGridArms` needs strict-linter proof-style repairs;
`CombinedArmCircuits.complement_reconstruction` needs an ordered finite-sum
rewrite; the mixed extraction removes one unused simplifier argument and
normalizes its finite-case hypotheses together. The four proof bodies of
`DeficitTwoVandermonde` are unchanged. These adaptations are recorded in the
source map; they do not change the claims.

The identical Vandermonde source found in two recovered research branches
is checked and counted once. Existing upstream near-critical/deficit-one
rank conclusions, and the already-upstream `(3,14,22,25)` finite example,
are not presented as new rank results. The contribution of this package is
the checked reusable algebraic source with explicit formal boundaries.

## Reproduction

From `submission_preparation_20261201`, with the recovered pinned runtime:

```sh
python3 lean_extended/verify.py
```

For another checkout of the same pins:

```sh
python3 lean_extended/verify.py \
  --mathlib /absolute/path/to/mathlib \
  --lean-bin /absolute/path/to/lean-4.33.1-linux/bin
```

The script checks both pins, builds sequentially in a fresh output directory,
uses `-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false
-DwarningAsError=true`, and separately imports and audits all 15 public
theorems. Its earlier unsuccessful runs are preserved as diagnostic records;
the accepted record is the `20261201T025745Z` run linked above. The audit
driver is not counted as a fifth proof module.
