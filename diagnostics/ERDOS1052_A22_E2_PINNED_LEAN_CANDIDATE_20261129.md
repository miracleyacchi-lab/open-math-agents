# Isolated Lean formalization: a=22, e=2*(odd) contradiction

**2026-11-29. Proof candidate, NOT yet verified by pinned Lean.**

This file is a focused formal counterpart to the one particularly
short collision certificate within the independently verified
115/117 finite-range certificate table.

The original unchanged parent, under the actual one-repeated-five
unitary-perfect balance,

```text
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,
```

proves every prime q≠2,5 occurs at most once across the LHS and
if such q divides a source, then q∈P.

When a=22 and e=2t with t odd,

```text
2^22+1=5*397*2113, so 2113|2^a+1,
5^2+1=26, so 13|5^e+1,
7|2113+1=2114, and 7|13+1=14.
```

Hence 2113 and 13 are DISTINCT members of P and their two
successor factors both contain 7. This forces 7² to divide
the successor product, contradicting the parent's squarefree
support condition. No assumption about a general upper bound
is used; only this one dyadic value is excluded.

Lean artifact:
- `diagnostics/Erdos1052TwentyTwoEvenFive.lean`
  - `no_shared_successor` (general no-collision lemma)
  - `no_twenty_two_with_five_exponent_twice_odd`
  - `unitary_perfect_no_twenty_two_with_five_twice_odd` (original FormalConjectures predicate and untouched support condition)
- `diagnostics/check_erdos1052_twenty_two_even_five_pinned.sh`
  pins the immutable official parent and checks permitted axioms.

Owner-side reproduction:

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-a22-even-five-lean-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_twenty_two_even_five_pinned.sh > .oma/check-a22-e2-pinned.sh
bash .oma/check-a22-e2-pinned.sh > .oma/a22-e2-pinned-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|Missing Lean|Unexpected axiom' .oma/a22-e2-pinned-result.txt | tail -80
```

Required marker to call the THREE new declarations accepted:
`ERDOS1052_TWENTYTWO_E2_THREE_LEMMAS_LEAN_KERNEL_ACCEPTED`
plus EXIT_CODE=0. **No such verdict has been supplied yet.**

Even after acceptance, a=22 with e odd or e≡4 mod8 and a>78
are still unaddressed by this branch. H2's uniform a upper bound
remains unsolved.
