# Erdős1052 H2: triangle obstructions on a = v₂(n)

Date: 2026-11-29. **Exact modular arithmetic is checked; newly
proposed Lean declarations are not yet known to pass pinned Lean.
The official uniform H2 bound remains open.**

The previous structural result is *independent of the parity of e*:
if p belongs to the squarefree odd support P and two odd primes
r,q different from 5 divide p+1, while q also divides r+1,
the resulting forced inclusion r∈P makes q² divide the successor
product. But on the RHS of the unitary-perfect identity each
odd prime distinct from 5 has exponent at most one.

Now suppose p divides `2^d+1`. For any odd t,
`2^d+1 | 2^(d*t)+1`. If the actual dyadic exponent is a=d*t,
the parent support-closure theorem forces p∈P, impossible.
This applies for **even and odd** e.

Three explicit exact witnesses:

| Dyadic d | Prime p dividing 2^d+1 | Prime r dividing p+1 | Prime q dividing both p+1 and r+1 |
|---:|---:|---:|---:|
| 34 | 137 | 23 | 3 |
| 86 | 173 | 29 | 3 |
| 758 | 4549 | 13 | 7 |

Therefore, under the exact H2 parent balance and for any odd t,
`a ≠ 34*t`, `a ≠ 86*t`, `a ≠ 758*t`.
This strengthens previously **odd-e-only** dyadic exclusions by
removing their five-exponent parity dependence. The third sequence
was not among the previously kernel-checked finite d=10,14,18,38
illustrations and is structurally distinct.

Integer checks:
```bash
python3 -I -X utf8 diagnostics/erdos1052_dyadic_triangle_seeds.py
```

Pinned Lean check of the four NEW declarations:
```bash
bash diagnostics/check_erdos1052_odd_five_local.sh
```

The checker also rechecks the other 24 research lemmas, including the
14 already accepted on the original research branch.
Do NOT treat exact integer checks or the existence of Lean source
as kernel acceptance. None of this gives an absolute bound on a.
