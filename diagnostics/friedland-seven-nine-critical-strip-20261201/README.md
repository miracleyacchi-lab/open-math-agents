# Friedland, fixed first dimensions 7×9: complete critical-width finite certificates

**2026-12-01. Exact modular arithmetic research; not official Lean-kernel acceptance.**

For tensor formats `7×9×c` with ordered axes and the Friedland critical constraint, the possible third dimensions are **9≤c≤48**, because `(7−1)(9−1)=48`.

- **c=9..25**: 17 earlier GF(2) literal tangent certificates are available on [research/friedland-seven-nine-rectangular-strip-20261129](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-rectangular-strip-20261129).
- **c=26..47**: the 22 **GF(3)** literal factor lists in [certificates.json](./certificates.json) pass direct full-row-rank checks for the complete tangent Jacobians. Recheck them using `python verify_certificate.py`. An initial c=26 certificate was published on [research/friedland-seven-nine-twenty-six-gf3-20261129](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-twenty-six-gf3-20261129); the later c values are deterministic extensions/reseeds from that fixed base.
- **c=48** is the already known mathematical critical-boundary case in the formal-conjectures source (`isGenericRank_of_eq_critical`).

Thus all **39 strictly interior ordered formats c=9..47** now have finite-field witnesses at the **exact dimension-count number** of rank-one summands

`r(c)=ceil(63*c/(c+14))`.

Each Jacobian has `63*c` rows and `r(c)*(16+c)` columns. Its entries are the three partial derivatives of the rank-one sum map at the stored factor triples. Full row rank modulo 2 or 3 guarantees a nonzero integral minor and hence surjectivity over the complex numbers. This is a finite, explicitly computer-assisted mathematical result for the **fixed (7,9) pair**, not a generic induction for arbitrary first dimensions.

## Verification and provenance

Each triple `[x,y,z]` in `certificates.json` is a base-three encoding of coefficient vectors of lengths 7, 9, and c. `verify_certificate.py` uses Python's standard library only; it builds every derivative coefficient and reduces over GF(3) using exact bit masks and MSB-first elimination. The archived search was checked independently using **LSB-first GF(3)** elimination for c=26..39 and **dense, exact GF(3)** elimination for c=40..47. These are independent finite arithmetic computations, not floating-point tests. The c=41 certificate required changing ten old first/second factors; the c=47 certificate required three such changes. The newly found certificates from c=27 onward were not previously Lean accepted.

The expected source paths are:
- `diagnostics/friedland-seven-nine-critical-strip-20261201/certificates.json`
- `diagnostics/friedland-seven-nine-critical-strip-20261201/verify_certificate.py`

To reproduce: run `python diagnostics/friedland-seven-nine-critical-strip-20261201/verify_certificate.py` at the repository root. The output ends in `ALL_TWENTY_TWO_FINITE_CERTIFICATES_VERIFIED` when all certificates pass.

**Unresolved:** conversion to Lean 4 under the pinned upstream definitions, all 7×m×m in H1 of [upstream PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348), all a≥8 in its H2, general strict rectangles, and the full original conjecture. An open reduction PR, a computer-assisted mathematical finite witness, and official CI acceptance are different things.