# Checked divisor-count refinement for the five-source forest

## Result and quantifiers

The principal new theorem is stronger than the range `s ∈ {0,1,2}`:

```lean
theorem ExactData.odd_divisor_count_le_five_roots
    (E : ExactData a e P)
    (hb : 0 < b) (hv : Odd v) (he : e = b*v) :
    v.divisors.card ≤ E.fiveForest.roots.card
```

It applies to every positive multiplier `b` and every odd `v`. Taking
`b = 2^s` proves the requested statement for every natural `s`, including
0, 1, and 2. The companion theorem gives

\[
\tau(v)=\#\operatorname{divisors}(v)\le r_5\le L_5.
\]

`r5` here is the cardinality of the actual root set constructed from exact
balance in phase 3; `L5` is its actual leaf count. Neither count is a
hypothesis. The final theorem assumes no packet factorization, positivity,
ordinary-prime existence, or injection: all of these are proved below.

Under the binary leaf theorem's hypotheses, the checked exact partition
also gives

\[
3+\tau(v)\le L_2+L_5=L_{\mathrm{total}}.
\]

## 1. Exact complete packet product

Set `B = 5^b` and

\[
N_d=\left|\Phi_{2d}(B)\right|\quad(d\mid v).
\]

[CyclotomicPackets.lean](CyclotomicPackets.lean) defines these integers
using `Int.natAbs`. Since `v` is odd, none of its divisors is divisible by
2. Mathlib's proved expansion identity at the prime 2 gives

\[
\Phi_d(B^2)=\Phi_{2d}(B)\Phi_d(B).
\]

Multiplying over all divisors and using the proved cyclotomic product
formula yields

\[
\left(\prod_{d\mid v}\Phi_{2d}(B)\right)(B^v-1)=B^{2v}-1.
\]

Here `v > 0` and `B > 1`, so `B^v - 1` is nonzero. Cancelling it in the
integers and taking multiplicative natural absolute values proves

\[
\prod_{d\mid v}N_d=B^v+1=5^e+1.
\]

This derivation uses the complete divisor set; it does not select a
subset of cyclotomic factors or assume their numerical coprimality.

## 2. Every packet has an ordinary prime divisor

For every divisor `d` of `v`, the index `2d` exceeds one. Mathlib's theorem
`Polynomial.sub_one_lt_natAbs_cyclotomic_eval` gives

\[
B-1<N_d,
\]

and hence `N_d ≥ B ≥ 5`. This is a proved library evaluation bound, not a
positivity assumption supplied by the final theorem's caller.

Every packet divides `5^e+1`. The source is congruent to 2 modulo 4 and
is not divisible by 5. Consequently no packet is divisible by 4 or 5.

An integer `N > 2` with `4 ∤ N` and `5 ∤ N` has an ordinary prime divisor.
If it is odd, any prime divisor works. If it is even, write `N = 2m`;
then `m > 1`, and a prime divisor of `m` is neither 2 nor 5. This is
proved as `exists_ordinary_prime_of_large_not_four_not_five`.

This argument applies uniformly to the `d = 1` packet as well. No
special primality claim about `B+1` is required, and the proof therefore
does not need `b ∈ {1,2,4}`.

## 3. Exact balance makes the chosen primes distinct

Choose an ordinary prime `q_d` dividing each packet. If distinct indices
`d` and `d'` chose the same prime, the two distinct factors in the exact
packet product would make its square divide the source. This contradicts
the phase-3 theorem `ExactData.ordinary_not_sq_five_source`, which is
derived from the original exact balance and the finite set of distinct
ordinary primes.

The code constructs an actual injective function from the finite subtype
of divisors of `v` into `ordinaryFactors (5^e+1)`. Finite cardinality
comparison gives the root count. The phase-3 identity

```lean
E.fiveForest.roots = ordinaryFactors (5^e+1)
```

and the proved generic inequality `roots.card ≤ leaves.card` then give
the leaf count. No primitive-prime-divisor theorem is used.

## 4. Literal upstream integer statements

[UpstreamDivisorCount.lean](UpstreamDivisorCount.lean) imports the frozen
phase-3 normalization. Under the literal `Erdos1052.IsUnitaryPerfect n`
and repeated-five predicate, it proves:

- `upstream_odd_part_divisor_count_le_five_roots`:
  `τ(v) ≤ card (ordinaryFactors (5^(n.factorization 5)+1))`.
- `upstream_odd_part_divisor_count_le_five_leaves`:
  `τ(v) ≤ card (actualFiveLeaves n)`.
- `upstream_H2_three_add_odd_part_divisor_count_le_total_leaves`:
  `3 + τ(v) ≤ card (actualLeaves n)` under the original
  `41 ≤ n.factorization 5` and `8 ∤ n.factorization 5` conditions.

All three also take the explicit decomposition
`n.factorization 5 = 2^s*v` and `Odd v`. The root and five-leaf bounds
need neither the H2 cutoff nor `s ≤ 2`.

## Verification and remaining scope

The three new Lean files compile under the unchanged Lean 4.33.1 and
Mathlib environment. Their printed axiom lists contain only
`propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry`,
`admit`, or new axiom declarations. All phase-3 files were left unchanged.

The result is a structural lower bound. It does not provide an absolute
bound on the binary exponent `a`. In particular, `τ(v)` remains 2 for
arbitrarily large odd primes `v`, so this divisor-count inequality alone
does not close the original existential absolute-bound target.
Local Lean verification is distinct from acceptance by an external
official problem checker; no such acceptance is claimed here.
