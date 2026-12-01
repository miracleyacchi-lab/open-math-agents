# Friedland: linear-grid tangent certificates and effective first-axis-four induction

**2026-12-01, research records only; original conjecture and PR #169348 H1/H2 are still OPEN.**

## Proof reports

- [General coordinate-compression / finite-field equivalence theorem](THEOREM_GENERAL.md): conditional on complex tangent surjectivity in an arbitrary a×b×c format, nonnegative integer coordinates up to max(a+b,a+c,b+c) suffice. With any prime p>max(abc!,a+b,a+c,b+c), a full-rank F_p certificate also exists (and conversely). This does not establish surjectivity of any open format.
- [Bounded robust a=4 witnesses](A4_ROBUST.md): simultaneously enforce tangent fullness and both rank-two projected annihilators, with all integer coordinates <=2m+6.
- [Deterministic polynomial-time a=4 algorithm](ALGORITHM.md): uses at most 4(m+1)+1 exact rank tests per width and coordinates <=4m+1. Independently documented complexity proof.
- [Effective a=4 induction](A4_CONSTRUCTIVE.md): from the 4×3×3 exact integer minor, adjoin two points and scan 4(m+1)+1 positive integer choices of one parameter; this preserves the projected annihilators and tangent rank, with integer coordinates <=4m+1. Uses no Zariski-open intersection step. Paper proof, not Lean checked.

## Strict verification scope

The local archive **friedland_linear_grid_20261201.zip** (SHA256 `6aba4526f96e8b90090b9a3f3d3ba019f96e003e5539dc141fbc7d3151a05318`) contains all three full proof notes, `verify_general_grid.py`, `verify_a4_robust.py`, `construct_a4_induction.py`, result JSON, logs and SHA256SUMS. The ZIP was tested for corruption and every file hash was verified. Its interior filenames are <=25 characters.

Local exact finite-field checks under 101: (4,m,m) m=3..9 and (7,m,m) m=7..9 have full-rank small-grid tangent witnesses; (4,m,m) m=3..11 also have full-rank *and rank-two projection normal* small-grid witnesses. The effective 4×m×m recursive construction was run for m=3..9 (least successful epsilon=2,3,4,5,6,7; the h=0 full-rank induction lemma was independently checked at each tested step), verifying rank at every stage. These tests support the proof, but do not prove the all-m statement by finite sampling.

Original a=4 proof and original numeric base certificates: [a4-square source](../friedland-h2-a4-square-20261201/THEOREM.md). Submitted parent reduction: [upstream #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348).

**No new Lean kernel run, official CI acceptance, or full Friedland conjecture proof is claimed.** Remaining first-axis families a>=8 and nonsquare formats require separate constructions.
