# Erdős 1052 — reproducible bounded triangle scan (2026-11-29)

This numerical investigation is *not* a proof of the assigned H2,
and no claim is made that a finite scan exhausts the possible exponents.

Run:

```bash
python3 -I -X utf8 diagnostics/erdos1052_triangle_sieve.py
```

Using prime p ≤ 100,000 and initial five-exponent d in [41,400],
the deterministic integer-only sieve finds **52 prime-triangle
certificates** (some with the same d).

Each certificate (d,p,r,q) verifies using exact integer arithmetic:
- p, r, q are primes distinct from 2 and 5, with p ≠ r;
- `5^d ≡ -1 (mod p)`;
- `r | p+1`, `q | p+1`, and `q | r+1`.

The *general* mathematical theorem proves that if the parent unitary-
perfect balance holds, then e cannot be `d*t` for **any odd t**.
The prime-successor graph's two incoming edges to q would cause
q² to divide the LHS even though the RHS supports q only once.

After applying only the original H2 *displayed exponent* condition
`e mod (2h) != h` for h in
`{5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}`,
the bounded scan still has 28 certificates for 26 distinct d.
This filtering alone does not check every other hypothesis of H2.

**Even d** from that surviving set, relevant for the previously weak
even-five-exponent branch:

```text
d=68, 86, 122, 134, 158, 172, 188, 214, 254, 302, 326
```

**Odd d** from the same displayed-filter scan:

```text
d=47, 59, 109, 127, 131, 137, 149, 173, 243, 269,
  281, 307, 331, 363, 379
```

Some odd d are already excluded by earlier parity and modular
results, so these are **not 15 independent new breakthroughs**.
For d even, `e=d*t` with t odd is always even, so those
families are not covered by the existing odd-five-exponent obstruction.

The separate Lean proof candidates on this branch explicitly
formalize the general triangle argument and instantiate d=68,
d=86, and d=379. Other rows are independent integer
witnesses requiring dedicated Lean instantiation before any
kernel-accepted claim.

Core issue still open: H2 demands a uniform bound on a=v₂(n),
not an ever-longer finite list of forbidden values of e.
