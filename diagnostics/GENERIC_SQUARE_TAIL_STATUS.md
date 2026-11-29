# Friedland: uniform all-a square-tail deduction (2026-11-29)

## Exact mathematical scope

Define
[
R(a,m)=\left\lceil\frac{a m^2}{a+2m-2}\right\rceil.
]
For **any** natural `a,m` satisfying `a ≥ 3`, `m ≥ a`, and
`a*(a-2)^2 < 2*m+(a-2)`, if the exact published private predicates

- `SixSliceTensor.Spans a m m (R a m)`, and
- `SixSliceTensor.Border a m 2 (R a m) a`

hold, then the separately kernel-accepted `Cross(a,2,a)` construction and
the existing `SixSliceTensor.grow` lemma imply

```lean
∀ t : ℕ, SixSliceTensor.Spans a (m+2*t) (m+2*t) (R a (m+2*t))
```

**at the sharp predicted rank**. The exact arithmetic `R(a,m+2*t)=R(a,m)+a*t`
was already independently kernel accepted by
[SevenCriticalCeilingGeneral.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/oma/Arxiv0805-cross-all-dimensions-20261128/diagnostics/SevenCriticalCeilingGeneral.lean).

Two adjacent seed/border pairs at `m,m+1` suffice for *both parities*,
hence every width `n≥m`. We can take a uniform arithmetic threshold
`m=stableStart(a)=a*(a-2)^2`, which satisfies the requisite inequalities.

**Important exceptional format:** `a=3,m=3` is 3×3×3, where the naive
dimension-count generic rank is defective. The fully uniform seed
hypothesis therefore starts at `a≥4`; the parity exceptions for
`a=3` must be handled separately. This prevents silently assuming
an impossible seed.

## Original target bridge

`GenericSquareTail.lean` also proposes:

- `bounded_square_tail_of_adjacent_seeds`: pass from complex `Spans` to
  the original **bounded integral-grid** existence predicate using the
  upstream `CriticalReduction.bounded_of_witness` theorem;
- `generic_rank_square_tail_of_adjacent_seeds`: use the upstream
  `R1.generic_of_bounded` theorem to obtain exactly
  `Arxiv.«0805.3777».IsGenericRank [a,n,n] (R a n)`.

The mathematical proof is a direct composition of already checked
general lemmas, with explicit seed hypotheses. The newly written combined
Lean declarations have **not yet been accepted by the pinned kernel**.
The proposed [verification workflow](../.github/workflows/verify-friedland-generic-square-tail.yml)
checks the exact upstream private reductions and audits every new theorem
for nonstandard axioms. At the latest check, no Actions run was created
for the newly added workflow. A successful run must precede any claim of
formal acceptance.

## Modular evidence bridge

[UniformTangentCertificate.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-uniform-modp-to-rank-20261129/diagnostics/UniformTangentCertificate.lean)
proposes a generic lemma for **all dimensions a,b,c**: an explicit
integer tangent Jacobian and exact right inverse over `ZMod p`, for a
prime `p`, imply the bounded-grid witness and (when the number of
summands is the dimension-count ceiling) the original
`Arxiv.«0805.3777».IsGenericRank [a,b,c] r` statement. This
is a reusable formal bridge; actual concrete factors and modular inverse
data still must be independently verified. Its new Lean test has not yet
been observed to complete.

## Present blockers

1. The uniform proposition above still demands finite seeds for **every**
   `a≥4`; there are infinitely many `a`. It is *not* a reduction of
   Friedland's entire conjecture to a fixed finite list. We still need a
   uniform construction of those seeds or another argument.
2. For each `a`, square widths below `stableStart(a)` and non-square
   admissible formats remain. The 3-odd exception is explicitly excluded
   by the original conjecture.
3. Seven-slice `Border 7 85 2 289 7` is not yet kernel accepted; a
   [two-error Lean fix](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/seven-85-border-actual-match-fix-20261129)
   addresses an old log's escaped variable references and `Fact (Nat.Prime 11)`.
4. The new exact seven-square split is pending official checking in
   [fork PR #16](https://github.com/miracleyacchi-lab/open-math-agents/pull/16).
   Upstream [PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794)
   merged its *parent* 7×9×9 four-way reduction, but that alone does
   not prove the full 7×9×9 target nor the unbounded conjecture.

## Validation policy

Do not promote a script-generated proof, a modular rank computation,
an unexecuted GitHub Actions workflow, or a conditional theorem into a
fully Lean-accepted proof. The proof of the complete conjecture requires
the unmodified original target with all branch hypotheses discharged,
no `sorryAx`, and only standard Lean axioms.
