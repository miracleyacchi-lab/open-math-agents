# Audit of the checked binary-exponent lower bound

[SmallBinaryLowerBound.lean](SmallBinaryLowerBound.lean) exports exactly:

```lean
∀ {a e : ℕ} {P : Finset ℕ},
  ExactData a e P → 0 < a → 2 ≤ e → ¬ 8 ∣ e → 14 ≤ a
```

No graph, leaf-count, search-range, or upper-bound premise occurs in the
printed declaration. `ExactData` retains only ordinary-prime support and
the original exact balance.

| Exponents | Checked contradiction |
|---|---|
| `0` | Excluded by `0 < a`. |
| `1,2,6,10` | Existing exact-balance exclusions from phase 3. |
| `3,9` | The binary source is divisible by `3²`. |
| `4,12` | Source prime `17` has successor `18`, divisible by `3²`. |
| `5` | Source prime `3` is reused by the successor of source prime `11`. |
| `7` | Source prime `3` is reused along `43 → 11 → 3`. |
| `8` | `257` and `11` both supply `3`, with `257 → 43 → 11`. |
| `11` | Source prime `683` has successor divisible by `3²`. |
| `13` | `2731 → 683`, whose successor is divisible by `3²`. |

Primality and all displayed finite divisibilities are checked inside Lean.
The finite case split is exhaustive only for the prefix `0,...,13`; the
theorem does not claim that exponent 14 is possible or that it is an
optimal lower bound.

The literal upstream wrapper has precisely the unitary-perfect predicate,
the repeated-five predicate, `41 ≤ n.factorization 5`, and
`¬ 8 ∣ n.factorization 5` as hypotheses. It concludes
`14 ≤ padicValNat 2 n` through the previously checked normalization.

The file compiled successfully under Lean 4.33.1. Both printed principal
axiom lists are exactly `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, or new axiom declarations. Existing phase-3
and previously completed phase-4 files were not modified.

This is a lower bound useful for initializing a search or a contradiction
argument. It is not an upper bound, a termination theorem for an unbounded
search, or a proof of the original absolute-boundedness target.
