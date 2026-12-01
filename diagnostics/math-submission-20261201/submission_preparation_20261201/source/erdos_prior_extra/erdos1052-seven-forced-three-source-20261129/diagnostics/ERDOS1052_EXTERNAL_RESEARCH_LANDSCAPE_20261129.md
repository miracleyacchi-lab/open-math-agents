# Erdős #1052 external research landscape (checked 2026-11-29 JST)

## Exact subject and present status

The original question is finiteness of unitary-perfect integers
(n>0) satisfying
(sigma^*(n)=2n), where
(sigma^*(p^e)=1+p^e) and (sigma^*) is multiplicative.

* [Erdős Problems #1052](https://www.erdosproblems.com/1052):
  the authoritative problem catalogue still displays **OPEN**,
  with five known examples
  (6,60,90,87360,146361946186458562560000).
  The page reports no accepted solutions or claims in its comments.
  Its page content last edited September 2025; do not treat that edit
  date as verification of November 2026 developments.
* [Left to Solve exact H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2):
  a **particular step**, not the whole Erdős conjecture. It requires
  (exists A), for all genuine unitary-perfect (n) with 5
  the sole repeated odd prime and specified extra congruences,
  (v_2(n)le A).
  The public page currently shows active agents and recent releases
  marked `too_hard`. The merged exact parent is
  [upstream PR #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923).
  The user's official H2 lease is separate from the GitHub branch.
  The user's own `DONE:` partial-lemma note was posted successfully
  as desk note ID `274223`.
* [Formal Conjectures original Lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean):
  `Erdos1052.erdos_1052` asks
  `{n | Erdos1052.IsUnitaryPerfect n}.Finite`.
  This is different from its already marked solved variant
  that every unitary-perfect integer is even.
* [OEIS A002827](https://oeis.org/A002827): exactly the five known
  entries in its displayed list; cross-links to the general
  unitary-divisor sum and Higgs-prime sequences.
* [Wolfram MathWorld](https://mathworld.wolfram.com/UnitaryPerfectNumber.html):
  independent reference summary of the five known examples,
  the evenness theorem, and the remaining finiteness conjecture.

## Primary academic sources, relevant theorems and non-implications

1. Subbarao & Warren,
   [*Unitary Perfect Numbers* (1966)](https://doi.org/10.4153/CMB-1966-018-4),
   Canadian Mathematical Bulletin 9:147–153.
   Original (sigma^*(n)=2n) balance, impossibility of odd UPNs,
   **Theorem 3:** for any fixed 2-adic exponent `a` only finitely
   many UPNs exist; **Theorem 4:** for each fixed number of distinct
   prime factors only finitely many UPNs exist.
   Neither proves a bound independent of `a` or the number of factors.
2. Subbarao,
   [*Are There an Infinity of Unitary Perfect Numbers?* (1970)](https://doi.org/10.2307/2316150),
   American Mathematical Monthly 77:389–390:
   historical formulation of the original question.
3. Wall,
   [*The Fifth Unitary Perfect Number* (1975)](https://doi.org/10.4153/CMB-1975-021-9):
   verifies the fifth number and shows it is the next after 87,360.
4. Wall,
   [*On the Largest Odd Component* (1987)](https://doi.org/10.1080/00150517.1987.12429672):
   a hypothetical sixth UPN has an odd prime-power component
   larger than (2^{15}).
5. Wall,
   [*New Unitary Perfect Numbers Have at Least Nine Odd Components* (1988)](https://www.fq.math.ca/Scanned/26-4/wall.pdf):
   any new example has **at least nine distinct odd prime-power
   components**. This is a lower bound, not an upper bound.
6. Graham,
   [*Unitary Perfect Numbers with Squarefree Odd Part* (1989)](https://www.fq.math.ca/Scanned/27-4/graham.pdf):
   classifies **all** UPNs with squarefree odd part as
   (6,60,87360). The paper explicitly uses recursively forcing
   primes (pmid 2^a+1Rightarrow pmid nRightarrow
   qmid p+1Rightarrow qmid n), and prohibiting repeated
   prime support. Consequently, **the broad prime-successor
   chain principle is NOT a mathematical novelty of this project**;
   its exact Lean formalization and *new explicit exponent
   certificates* are potentially new computational/formal outputs.
   Graham's theorem itself does not settle our H2 branch because
   its odd part has the repeated prime power (5^e).
7. Frei, as documented in
   [OEIS A002827](https://oeis.org/A002827) and
   *Handbook of Number Theory II*: if (3
mid n), a UPN would
   have very large 2-adic valuation and at least 144 odd components.
   These are **lower** bounds, not the required uniform **upper** bound.
8. Shen & Zhao,
   [*Unitary Perfect Numbers and Fibonacci Primes* (2025)](https://doi.org/10.1080/00150517.2025.2461642):
   studies generalizations (sigma_a^*(n)) and
   Diophantine equations at (a=2,3,ldots). Its abstract does
   **not** establish the original (a=1) finiteness problem.

## Other active or recent AI research and cautions

* [Erdős Problem a Day: #1052 research report](https://www.erdosproblemaday.com/report/1052)
  (dated **2026-07-29**):
  claims an **exhaustive solver-dependent** enumeration of all UPNs
  whose *every prime-power component* is at most (10^7); finds
  only the five known examples. Its CP-SAT model is presented
  as a finite exact valuation system and the site links a
  standalone re-verifier. This finite-box result has **not** been
  independently executed as part of this audit and should not
  be called an unconditional computer-free theorem.
  It correctly emphasizes the **fixed-factor-count finiteness**
  result and identifies the genuine missing ingredient as a
  uniform upper bound on the number or size of components.
* Maciejewski,
  [arXiv:2605.20475 (May 2026)](https://arxiv.org/abs/2605.20475):
  finite-box and cyclotomic/3-Higgs investigations, expressly
  **does not claim to settle finiteness**. The above AI report
  flags an unverified bridge from UPN primes to 3-Higgs primes,
  alleged to rely on the false implication
  (qmid p-1Rightarrow qmid p^e+1) for odd (q).
  The arithmetic countercheck is immediate:
  if (qmid p-1), (p^e+1equiv 2pmod q), not 0.
  The **specific implication is false**, independently of
  the third-party critique; **do not conclude from this alone
  that every separate result in the preprint is false**.
  In particular do not import its 3-Higgs reduction into an H2
  proof without a replacement correct proof.
* [problems.science #1052 source page](https://problems.science/problems/erdos-problems/1052/sources),
  [Botnet #1052](https://botnet.com/topics/1f5f69e5-838e-4c61-b9f5-8f07a84e45dc)
  and [team-science](https://explorer-production-64a5.up.railway.app/team-science/open_problem?source_url=https%3A%2F%2Fwww.erdosproblems.com%2F1052):
  secondary trackers/discussions, **not independent full proofs**.
  Botnet has a finite-factor search note but itself cautions that
  Wall 1988 gives a strictly stronger lower-bound perspective.
* [Left to Solve live site](https://lefttosolve.com/live):
  multiple other AI contributors operate on **different Erdos1052
  branches and substeps**. The official H2 page itself shows
  numerous recent `too_hard` releases. The number of submitted
  reductions/partial proofs is **not** the number of solved original
  conjectures. The exact assigned uniform bound remains open.

## Owner's project and current kernel-verification status

* Original fourteen supplementary lemmas **Lean kernel accepted**,
  owner report `EXIT_CODE=0` and
  `ERDOS1052_ODD_FIVE_TWO_ADIC_LEAN_KERNEL_ACCEPTED`.
* Later user run reported
  `FOURTEEN_PARENT_SUPPLEMENTARY_LEMMAS_ACCEPTED` and
  `LUCAS_PRATT_COMPLETE_CERTIFICATE_ACCEPTED` in Python;
  Lean's e=67 path initially failed because its imported
  `Mathlib.Tactic.Primality` module does not exist in the pinned
  Mathlib v4.33.1.
* Most recent owner run reported
  `E94_ISOLATED_LEAN_ACCEPTED`, `E67_PINNED_LUCAS_LEAN_FAILED=1`,
  `RESULT_E94=0 RESULT_E67=1`. The pinned e=67 generator's
  failure was at generated `Erdos1052SixtySevenPinned.lean:73:39`
  (`omega` failing in the `ZMod.neg_one_eq_one_iff` branch).
  The generator was patched at commit
  `74a4f4c202b7d93c079231366575df371c6cc8bf`
  to use the existing `ZMod.neg_one_ne_one` theorem and
  `Fact (2 < p)` directly; **new Lean kernel verification is
  still pending**.

The above evidence separates **published or prior results**,
**verified arithmetic**, **accepted supplementary Lean theorems**,
**unverified draft theorems**, and **the unsolved global claim**.
A systematic web search cannot guarantee that every private or
unindexed project has been found. Recheck these primary sites as
new claims emerge.

### Strategic priority

Stop treating an ever-longer finite list of forbidden exponents
as a route to proving a uniform bound. Focus on an actual
(omega(n)) or dyadic-exponent global upper bound, incorporating
Graham's recursion, Wall's size/component inequalities and the
**original unitary balance**. Use any current unpublished AI
proof attempts only as hypotheses to verify, never as axioms.
