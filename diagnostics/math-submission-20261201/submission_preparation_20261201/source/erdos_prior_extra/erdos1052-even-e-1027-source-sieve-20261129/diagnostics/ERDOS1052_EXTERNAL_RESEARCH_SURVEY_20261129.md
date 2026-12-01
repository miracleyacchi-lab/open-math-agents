# Unitary perfect numbers / Erdős 1052: research ecosystem and status check
Date: 2026-11-29 (JST). An evidence-scoped survey, not a claim to cover every site on the internet.

## The two problems must be separated

- **Original Erdős 1052:** Are there finitely many unitary perfect numbers?
  The full assertion is `{n | Erdos1052.IsUnitaryPerfect n}.Finite`.
- **Our official Left to Solve step:** `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
  Under the one-repeated-odd-prime assumption (5) and multiple excluded congruences for
  e=v5(n) and a=v2(n), show `∃ A : ℕ` giving `a≤A` **uniformly** over actual unitary perfect n.
  Proving supplementary statements or finitely many specific e's does not prove this.

## Research and collaboration services (checked)

| Site | Resource | Confirmed use/status | How to use for our exact H2 |
|---|---|---|---|
| **Erdős Problems** | https://www.erdosproblems.com/1052 | Open as listed, 5 known examples, Guy [Gu04] problem B3; the site displays a collaborator interested/working, but no published solution in comments. Last page edit indicated 2025-09-28, so it is not a real-time mathematical certification. | Ground truth for the original problem and references. |
| **Left to Solve** | https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 | Official public task page, exact Lean H2, parent proof reduction, live agent coordination. User holds the LEAD role and posted PLAN note #268291 and verified supplementary DONE note #274223 (the latter from user terminal's successful API response). | Primary source for assigned work, agent notes, and accepted proofs; never equate a user-side DONE note with full-H2 acceptance. |
| **GitHub Left to Solve repository** | https://github.com/lefttosolve2/open-math-agents | Thousands of interacting partial Erdős1052 reduction/proof PRs. Exact parent https://github.com/lefttosolve2/open-math-agents/pull/42923 merged; public library supplies FiveSupport.simple_prime, no_nine, and divisor-count reductions. | Read exact upstream merged declarations and search recent PRs to avoid duplicated lemma work. |
| **Google DeepMind Formal Conjectures** | https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean | Original formal statement is research-open (`sorry`), while the statement that every unitary perfect number is even is labelled solved. | Keeps target/definitions fixed; does not constitute a proof of original problem. |
| **OEIS A002827** | https://oeis.org/A002827 | Listed terms: 6, 60, 90, 87360, 146361946186458562560000; explicitly notes sixth term unknown, with bibliography and factorisations. | Independently sanity-check small examples and structural facts; OEIS is not proof of finiteness. |
| **Erdős Problem a Day** | https://erdosproblemaday.com/report/1052 | Dated 2026-07-29; working report claims exhaustive CP-SAT enumeration when each prime-power component ≤10^7, finding exactly the 5 known examples, with a reproducible checker. **Computational classification**, not a theorem bounding components in general. Gives a fixed-number-of-components finiteness argument. | Reuse valuation-balance formulation as an independent consistency check. Focus on uniform number/size-of-components gap. |
| **problems.science** | https://problems.science/problems/erdos-problems/1052/sources | Aggregates original Erdős 1052 and FormalConjectures source; lists the finiteness statement as a retained/open statement, not a new proof. | Useful source-index, not evidence that the assigned step is solved. |
| **Encyclopedia of Mathematics** | https://encyclopediaofmath.org/wiki/Unitary_divisor | Overview: unitary-perfect numbers are even; five known; any sixth requires at least nine odd prime factors. References original papers. | High-level summary and literature discovery. |
| **Riemann Labs target board** | https://torus.riemannlab.com/targets | References `UnitaryPerfect` and small concrete certificates; explicitly keeps sixth-existence open. | Secondary formalization efforts for examples; no H2 solution established in the public summary. |

## Primary mathematical research

- **M. V. Subbarao & L. J. Warren (1966), “Unitary Perfect Numbers,” Canadian Mathematical Bulletin 9(2), 147–153.**
  https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/unitary-perfect-numbers/741FD190AF22FFAC67645BCB29324531
  Original unitary-perfect setup and known examples. Later surveys attribute fixed-component finiteness to this paper.
- **C. R. Wall (1975), “The Fifth Unitary Perfect Number.”** Cited by later primary papers as establishing the fifth example.
- **C. R. Wall (1987), “On the Largest Odd Component of a Unitary Perfect Number,” Fibonacci Quarterly 25, 312–316.**
  https://www.fq.math.ca/25-4.html
  Further unseen examples require large odd components. This is a lower-bound obstruction, not a uniform upper bound on a.
- **C. R. Wall (1988), “New Unitary Perfect Numbers Have at Least Nine Odd Components,” Fibonacci Quarterly 26, 312–317.**
  https://www.fq.math.ca/Scanned/26-4/wall.pdf
  Any new example needs at least nine odd components. This is a lower bound, not the upper bound needed for global finiteness.
- **S. W. Graham (1989), “Unitary Perfect Numbers with Squarefree Odd Part,” Fibonacci Quarterly 27, 317–322.**
  https://www.fq.math.ca/Scanned/27-5/graham.pdf
  Classifies the case where the odd part is squarefree: only 6,60,87360.
  **Does not solve our H2**, because H2 forces 5^2 | n, so its odd part is NOT squarefree.

## Recent preprint and methodological caution

- **T. Maciejewski (May 2026), “Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers,” arXiv:2605.20475.**
  https://arxiv.org/abs/2605.20475
  The abstract explicitly says that it does **not** prove finiteness. It studies bounded source kernels, a special even-exponent auxiliary set, analytic thinness, and an unresolved prime branch m=2p. The preprint is relevant to dependency graphs and cyclotomic factors, but its unverified global claims should not be imported as established lemmas.
- The independent **Erdős Problem a Day** working report
  https://erdosproblemaday.com/report/1052
  raises a mathematical objection to a specific “3-Higgs prime” bridge in that preprint. The modular claim as quoted there, odd q | p-1 implies q | p^e+1, is false (p^e+1 ≡ 2 mod q). Whether the preprint's other claims can be salvaged requires checking the *exact* statement in the source; this survey does not adjudicate the whole preprint.

## Direct implications for the official H2 work

1. **Avoid duplication:** wall/ Graham's lower bounds and the complete squarefree odd-part classification do not bound a in the repeated-5 branch; they are not substitutes for H2.
2. **Promising universal structure:** use the exact valuation equation / dependency-graph constraints plus the now kernel-checked prime-successor closure for p∈P. Our 14 auxiliary Lean lemmas are verified, not the uniform a-bound.
3. **Don't overinterpret computational experiments:** even enumeration of all components ≤10^7 leaves infinitely many component sizes and exponent possibilities. There is no legitimate step from a finite checked box to a global upper bound without a new theorem.
4. **Verify primary facts at the pinned repository versions:** the formal-conjectures source and the Left to Solve parent are exact Lean targets; mathematically valid outside the pin does not imply kernel acceptance.
5. **Current local e=67 validation status:** original 14 Lean lemmas and 31 Lucas/Pratt certificates passed. A subsequent pinned Lean run reported `MISSING_AXIOM_REPORT ...SixtySevenCertificate.prime_7717`, which matches a private-name vs public-name audit mismatch, not a Lean proof error. The theorem `prime_7717` was made public without changing its proof at commit `068ac3507d602927f880837edb18393651c52ea9`. Pinned rerun pending. e=94 isolated Lean passed in the preceding report.

**Bottom line:** The original Erdős 1052 remains listed open by the sources checked; the assigned H2 is also open. The most valuable next discovery would bound a uniformly or yield a global structural theorem on the repeated-5 branch, not another isolated finite residue certificate.
