# Erdős 1052 H2 — support-cardinality parity when e is odd

**Status:** elementary consequence of the unchanged published
unitary-perfect balance and already proved odd-e support lemma.
No separate pinned Lean kernel acceptance is claimed here.
Does not solve H2's uniform upper bound on a.

## Conditions

Take
`n=2^a 5^e ∏_{p∈P} p`, a>0, with P a finite
set of distinct odd primes other than 5, satisfying

```text
(2^a+1)(5^e+1)∏_{p∈P}(p+1)
 = 2^(a+1)5^e∏_{p∈P}p.           (E)
```

Assume e is odd. The already-owner-kernel-accepted lemmas
show a≡2 (mod4), 3∈P and that each p∈P other than 3
satisfies p≡1 (mod3). Odd primes q≠5 dividing p+1
must also belong to P.

## Structural parity theorem

Write k_p=v₂(p+1), t_p=v₅(p+1).

For p∈P other than 3, p≡1 mod3, so p+1≡2 mod3.
Any prime divisor of p+1 outside 2 and 5 must belong to P,
and because 3∤p+1, such a prime is 1 mod3.
Therefore factoring p+1 and reducing modulo3 gives

```text
2 ≡ p+1 ≡ (-1)^(k_p+t_p) (mod 3).
```

Thus **k_p+t_p is odd** for every p∈P\{3}.
For p=3, p+1=4, so k_3+t_3=2 is even.

Taking exact 2- and 5-adic valuations of (E) yields

```text
sum_{p∈P} k_p = a,
sum_{p∈P} t_p = e - v5(2^a+1).
```

Summing the local parity relations, using that a is even
and e is odd, proves

```text
|P| ≡ v5(2^a+1)  (mod 2).
```

More explicitly, a=2m with m odd (because a≡2 mod4).
The classical lifting-the-exponent identity for the prime 5
gives `v5(2^a+1)=v5(4^m+1)=1+v5(m)`. Hence

```text
e odd  ==>  |P| ≡ 1+v5(a/2) (mod 2).
```

**Consequence for the residual H2 branch:** In the
even-a setting with e≥41, 8∤e, and a≥242,
the independent support-product bound already gives |P|≥12.
When v5(a/2) is even (in particular, when 5∤a/2), the
new parity condition requires **|P|≥13**. When v5(a/2)
is odd, parity only forces |P| to be even and the known
bound remains |P|≥12.

No upper bound for a is obtained.

## Exact positive controls

`diagnostics/erdos1052_odd_e_support_parity_controls.py`
rechecks the identities for n=60 (a=2,e=1,P={3})
and n=87360 (a=6,e=1,P={3,7,13}).
These are already known unitary-perfect numbers; e=1
does **not** satisfy the unique-repeated-odd-prime-five
condition of the residual H2 branch e≥41, but the
general algebraic identity and parity theorem apply.

This general theorem is supplied as a mathematical
derivation and numeric positive controls, **not** as a
Lean kernel-accepted declaration. The strict original
H2 finiteness problem remains unresolved.
