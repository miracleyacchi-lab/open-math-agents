# Erdős 1052: PR / construction review

Reviewed 2026-11-30. Read-only; no external posts or repository mutations.

## Scope and conclusion

Starting from the earlier 03:55 UTC main snapshot, searched Erdős1052 PRs created from 04:00 UTC onward (71 hits in the retrieved query), plus older PR bodies mentioning construction, infinitude and unboundedness. This is a targeted review, not an exhaustive classification of every PR. Main when retrieved was **fedf8b6d92e550c35ee75e17a5615bfaffe8c6ac**, commit time **04:50:24 UTC**.

The selected new results strengthen finiteness under a bounded number of factors and necessary source restrictions. **None of the inspected theorem bodies constructs an infinite family of actual unitary perfect numbers or proves a uniform binary-exponent bound for the current sole-repeated-5 branch.** The new whole-problem reduction R41 still assumes that bound as H2. In particular, existence of long abstract prime chains does not become existence of exact balanced solutions.

The strongest relevant older construction result found is the exact finite closure reconstruction in PR #45166. It removes an existential tail for each fixed exponent, but leaves finiteness of the exponents open. A separate merged result #90675 excludes certain towers at a *fixed* odd core; its quantifiers do not exclude a family in which the core changes with the tower.

## Definition / historical source check

For n > 0 with prime-power components p_i^{a_i},
\[
\sigma^*(n)=\prod_i(1+p_i^{a_i}),\qquad
n\text{ unitary perfect}\iff\sigma^*(n)=2n.
\]
A unitary divisor d of n satisfies gcd(d,n/d)=1. These are the definitions used by the original papers and formal-conjectures.

Primary-source verification:

- **Erdős Problems #1052** asks whether the set of unitary perfect numbers is finite. The page retrieved through both search systems reports OPEN and lists five known examples:
  6, 60, 90, 87360, 146361946186458562560000.
  URL: https://www.erdosproblems.com/1052 .
  Current-search reference: **turn240795027search0** (also earlier turn672047290search0).
  Its stated last edit is 2025-09-28 and search crawl is five months old; direct open returned 403. Therefore this is a checked report from the official problem page, not an independently exhaustive literature census as of this minute.
- **Subbarao–Warren (1966)**, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9(2),147–153, DOI https://doi.org/10.4153/CMB-1966-018-4 .
  The publisher's extract gives the definition, multiplicativity and the first four examples. It is historical, not evidence that there are only four today.
  https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/unitary-perfect-numbers/741FD190AF22FFAC67645BCB29324531 .
  Web references **turn432302621view0**, **turn118580995view0**.
- **Charles R. Wall (1975)**, *The Fifth Unitary Perfect Number*, Canadian Mathematical Bulletin 18(1),115–122, DOI https://doi.org/10.4153/CMB-1975-021-9 .
  The actual paper was opened. Page115 gives the fifth example, product criterion and prime-power restriction; pages116–117 explain the finite search below that example. This proves it is the next example after87360, not that all examples have been classified.
  PDF: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B1919CB85AE1D97A7BAD3842B6E2AFB4/S000843950006598Xa.pdf/the-fifth-unitary-perfect-number.pdf .
  Web reference **turn432302621view1** (also **turn240795027search7**).
- **Subbarao–Cook–Newberry–Weber (1972)**, *On unitary perfect numbers*, Delta3,22–26, author-hosted PDF:
  https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf .
  Search OCR verifies the product formula and five historical examples; full theorem text was not reliably extracted, so no new theorem is attributed here. Web reference **turn240795027search9**.
- Formal target source:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean .
  Web reference **turn672047290search2**. It defines positive unitary-perfect n through the sum of proper unitary divisors and asks finiteness.

Note: the Encyclopedia of Mathematics search text has a typo in the factorization of90 (it prints3^3 rather than3^2). It was not used for that factorization or as a primary proof source.

## New PRs: actual theorems and audit evidence

For the five new PRs below, the changed Lean file was fetched at the exact head SHA, and the decoded **check** job log was obtained through the dedicated workflow-job-log tool. Each contains:
"accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound".
This authenticates the submitted statement under its imported hypotheses; it does not close the whole conjecture.

| PR | Head SHA | Exact relevant content | CI job |
|---|---|---|---|
| https://github.com/lefttosolve2/open-math-agents/pull/136963 | ae7f104be4b6390858dfb589e27737c845700b94 | Positive A, fixed B,K; finite S of positive integers with card S ≤ K and (x+1)A∏(1+p)=xB∏p imply a uniform bound on x. Dickson compares two coordinatewise ordered tuples. | 141632772642 |
| https://github.com/lefttosolve2/open-math-agents/pull/137114 | ab4d885a1863c1b0a4321d9d188759a799f74fa2 | Same generic positive-factor bound, proved by a maximal product below B/A; then applies x=4^m. | 141634046945 |
| https://github.com/lefttosolve2/open-math-agents/pull/136804 | aa937a27ba97b734a1ee7841474acc2b9ce1949e | For a>0, if prime p divides1+2^a and p+1 is a power of2, then p=3. Hence direct Mersenne divisors of a fixed-core unitary numerator belong to its fixed prime support plus3. | 141631716152 |
| https://github.com/lefttosolve2/open-math-agents/pull/137555 | a89521e6205ff07c8e15be453083f516b54f0016 | For b>0, odd q≥3, e≥0, at least e distinct prime divisors of2^(q^(e+1)b)+1 satisfy q²|(p−1). Uses exact multiplicative orders from Bang's theorem. | 141637936488 |
| https://github.com/lefttosolve2/open-math-agents/pull/137448 | c43d4b41b4f09173163c2222a2ca7754806c3de6 | R41 adds a Φ12 prime-forcing law as H1; **H2 remains a uniform bound on v2(n)** for all eligible actual solutions with v2(n)≥4. Main proves H1→H2→finiteness. | 141637416780 |

These PRs were open/unmerged when metadata was read. CI accepts their merge-test snapshots; the CI excerpts record those exact merge SHAs, so the correspondence is auditable.

Interpretation:

1. The Dickson lemmas are useful for bounded-cardinality subcases. They do not supply that cardinality bound. One may incorporate5^e as another positive factor with A=1,B=2 to see why any family with unbounded a in our branch must have unbounded |P|.
2. The Mersenne restriction is about **direct divisors of2^a+1**. It does not say every Mersenne leaf deeper in a predecessor forest is3.
3. The Bang lower bound grows roughly with the logarithm of the exponent along its tower. Increasing source factor counts are compatible with an increasing binary budget; the theorem alone supplies no contradiction.
4. R41's cyclotomic conditions are necessary constraints. Its H2 is not an independently proved estimate.

## Older work relevant to constructive/nonbounded approaches

### #45166: exact finite reconstruction, not an exponent bound

https://github.com/lefttosolve2/open-math-agents/pull/45166

Merged; head **866a4427504122c8c5f6f606e91368654277161a**. CI job **141139618623**, accepted at2026-11-28T22:31:25Z with only the three permitted axioms.

The public lemma **canonical** assumes finite T, all p∈T odd prime with p∤d, and
\[
(2^a+1)\prod_{p\in T}(1+p)=2^h d\prod_{p\in T}p.
\]
Define P(x) as prime divisors of x excluding2 and those dividing d, and F(S)=S∪⋃_{z∈S}P(1+z). Then
\[
F^{[a]}(P(2^a+1))=T.
\]
The proof first establishes the exact supplier condition p∈T iff p divides the seed or some larger z∈T has p|(z+1). An unreached p after t rounds implies (p−1)2^t≤2^a, so no prime can remain unreached at t=a.

The reduction's remaining H1,H2 explicitly ask finiteness of the exponents whose canonical closure satisfies the exact product equation. This is a rigorous finite test for each input exponent and a useful precursor to the current two-source closure; it is not evidence for infinitely many accepted inputs.

### #71921: compactness exposes a genuine missing simultaneous-realization obligation

https://github.com/lefttosolve2/open-math-agents/pull/71921

Merged; head **d2f041cd52f7184d0504b17bcc673cbb257b92b1**. CI job **141270108225**, accepted at2026-11-29T08:21:25Z.

This concerns a fixed exceptional allocation in the repeated257 branch, not the present repeated5 branch. Failure of the Mersenne-count bound forces one of two persistent patterns: infinitely many Mersenne primes whose **every finite subset occurs together in an actual balanced support**, or two disjoint infinite ordinary prime paths whose **finite prefixes occur together in actual supports at arbitrarily large counts**.

H1 and H2 negate precisely those strengthened realizability statements. Thus infinitely many primes in a convenient recurrence is insufficient: common balanced realization must also be supplied. No converse construction of actual solutions is proved.

### #90675: one fixed-core tower is impossible

https://github.com/lefttosolve2/open-math-agents/pull/90675

Merged; head **bdcced5c6292f569d97d466c61f8bb57029246bd**. CI job **141350955350**, accepted at2026-11-29T12:59:00Z.

The theorem **tower_impossible** fixes c≠0 and prime p≥5. It rules out the statement that every x_i=(2^(p^i)+1)/3 satisfies both an expansion bound controlled by c and the universal marked-multiplicative inequalities called MarkPass c x_i. A late cyclotomic layer at least doubles the expansion ratio, eventually contradicting the fixed-core bound.

It is an obstruction to a particular nested construction at fixed c. In our branch c=5^e may vary, so importing this theorem does not yield a uniform e or a bound.

### #104809: bounded whole-component overlap implies finiteness; CI unresolved in this review

https://github.com/lefttosolve2/open-math-agents/pull/104809

Open; latest head **18762978a264e131775554d30f95f60ee1557c91**.

For each odd prime component x=p^{v_p(n)}, form h=(x+1)/2. Let B(n) be bases p with gcd(h,n/h)>1. The actual public theorem **finite_of_shared_rows(k)** proves only finitely many unitary-perfect n have |B(n)|≤k. **finite_iff_uniform_shared_rows** gives the equivalence between global finiteness and a global bound on this count. No restrictions on exponents are imposed. It counts halving-chain starts by≤2|B|+1, then uses finite chain-block product gaps.

This is structurally useful but leaves a new combinatorial count unbounded. B(n) includes sharing at2 as well as odd primes; it must not be identified simply with the set of sources supplying5.

The author claims local checker success and a42-theorem audit. The connector returned no PR workflow runs for **any of the four commit SHAs** in this PR. Therefore this review does **not** independently certify CI acceptance for that head. The source and exact metadata were saved for possible local replay; the mathematical statement was inspected, not recompiled here.

## Reuse / limitations

- Source snapshots and metadata are in **pr_sources/pr<number>.lean** and **pr<number>.json**.
- The eleven independently checked job excerpts, including the follow-up below, are **pr<number>_ci_excerpt.txt**; #104809 has no such file.
- No file here claims the original conjecture or the current H2 has been proved.
- The citations above are provenance pointers, not a claim that all literature or every new PR was reviewed.
- A parent agent must open/search the cited web reference itself before using a subagent web citation in a final answer.

## Follow-up: odd-multiple extensions already classified (#77170 / #78561)

This was found during the follow-up search for constructions preserving an old support. It is more directly relevant than the initial candidates.

- https://github.com/lefttosolve2/open-math-agents/pull/77170
  - merged; head **b1213e04d576bc9160b026a9f866ca49f1e18954**
  - file **proofs/Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R4.H2.lean**
  - CI run46246140595 / job141293606645; accepted2026-11-29T09:27:52Z, standard three axioms.
- https://github.com/lefttosolve2/open-math-agents/pull/78561
  - merged; head **47d73c2b5ca4a8038009570f12bf823f0f3e97ba**
  - file **reductions/Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R4.H1.R1.lean**
  - CI run46248277484 / job141300323809; accepted2026-11-29T09:54:23Z, standard three axioms.
- Their merged parent:
  https://github.com/lefttosolve2/open-math-agents/pull/64923
  - head **cc6df007e66e20f6bde6ae63f93b2ce99ade0045**
  - file **reductions/Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R4.lean**
  - CI run46229433368 / job141241719783; accepted2026-11-29T06:12:51Z.

The full files, including final OMA.solution or reduction main, metadata and CI excerpts are saved alongside the other snapshots.

### Complete type (the stronger form in #78561)

The declaration is in the global namespace **NeutralExtension**. There is no outer namespace, no implicit section variable, no bound on cardinality, and no exclusion of3 or5 from T. The only prime restriction is that every element of T is prime and is not2.

~~~lean
theorem NeutralExtension.unconditional_unique_multiplier
    {b m : ℕ} (hb : 5 ≤ b) (hm : 1 < m) (odd : Odd m)
    (ext : (fun (d a : ℕ) =>
      ∃ (Q : ℕ) (T : Finset ℕ),
        (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧
        (2^d+1)*Q=2^a+1 ∧
        Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) b (b*m)) :
    m.Prime ∧ Odd m ∧ m ∣ b ∧
      ∀ r : ℕ, r.Prime → Odd r → r ∣ b → r=m
~~~

The immediately preceding **NeutralExtension.no_three_multiplier** derives ¬3∣m from the same neutral balance (even without hm). It is used to discharge the explicit ¬3∣m hypothesis of the earlier #77170 theorem.

Also public is **NeutralExtension.forced_pair**:
if d≥5, a≥3d, and the same neutral quotient balance holds from d to a, then d+1 and2^(d+2)−3 are prime. Its proof forces actual vertices2^(d+1)−1 and2^(d+2)−3 in T.

### Application check to exact E preserving e and support

Suppose E(b,e,P) and E(bm,e,P') both hold, m>1 odd, P⊆P', and all P/P' elements are the designated distinct ordinary primes. Let T=P'\P. The factors for5^e and the old P cancel because positive. Oddness gives2^b+1 divides2^(bm)+1, so define Q as the integer quotient. Canceling the old balance gives exactly
\[
Q\prod_{p\in T}(p+1)=2^{bm-b}\prod_{p\in T}p.
\]
T consists of odd primes, which is enough for the public theorem. No repeated-prime bound, source allocation, squarefree seed assumption, or exclusion of3/5 is an extra hypothesis of that theorem.

Consequently, any such proper extension from b≥5 has multiplier equal to the unique odd prime factor of b. Given three nested exact supports at b, bm, bmn with m,n>1 odd and fixed e, the theorem on the first/last pair makes mn prime, impossible. This is a mathematical corollary of the existing checked theorem plus the stated cancellation, rather than a newly checked Lean corollary in this review.

In fact support nesting follows automatically for fixed e under an odd multiple of the binary exponent. If p were the largest prime in P\\P', the lower balance supplies p either from a lower seed or from q+1 with q>p in P. Both lower seeds divide their corresponding upper seeds. In the second case maximality puts q in P'. Thus p divides the upper left side and, as p is neither2 nor5, the upper balance forces p∈P', a contradiction. Equivalently, apply monotonicity of canonical successor closure. Therefore the three-point-chain exclusion holds for arbitrary actual fixed-e solutions ordered by proper odd divisibility of exponents, without separately assuming nested supports. It still permits an infinite antichain of exponents and does not prove global finiteness.

Important implementation note: #78561 inlines many declarations also present in #77170, with the same global namespace names. Import only the stronger reduction module when reusing it; importing both full files together would risk duplicate declarations.

### Classical one-prime extension search

The targeted query did not find a primary-paper statement of the exact one-new-prime Fermat extension identity. This is a negative search result, not a novelty claim. The1966 original PDF is now fully readable:

https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf

Web refs **turn118423588view0**, **turn659171873view0**. Theorems3 and4 on pp152–153 explicitly prove finiteness at fixed binary exponent and fixed number of distinct prime factors, respectively. The earlier general product/Dickson observations should not be presented as new mathematical finiteness principles.

## Primary check of arXiv:2605.20475v2

The arXiv abstract and full HTML were directly retrieved, so existence, title and scope are verified independently of secondary descriptions.

- Tom Maciejewski, *Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers*.
- v1 submitted2026-05-19; v2 revised2026-05-24.
- https://arxiv.org/abs/2605.20475v2 — web reference **turn821891525view0**.
- https://arxiv.org/html/2605.20475v2 — web reference **turn821891525view1**.

The stated results concern bounded source enumeration, finite exclusion through a=10000, and bounds for an auxiliary even-index set. The author explicitly leaves global finiteness open.

There is a concrete gap in the proposed connection to unitary perfect numbers: Proposition1's proof uses p−1 | p^e+1 for odd e. This fails already at p=5,e=1:4 does not divide6, even though5 occurs simply in the known example60. In general p^e+1≡2 (mod p−1). The text also invokes an unsupported universal exponent cap. This invalidates the supplied argument for that proposition; it does not by itself disprove the proposition. The computational certificates were not rerun here, and no result from this preprint is used as a proof of the present H2.

## Independent type/scope audit of the new bridge

Read **NeutralBridge.lean** and **OddExtensionObstructions.lean** after the root's successful Lean run.

- Both exact integer balances use the same e.
- Support inclusion is obtained from the proved seed-divisibility monotonicity result; it is not an additional hypothesis.
- The quotient support T=Q\\P consists of odd primes. This is precisely the upstream interface and needs no further exclusions.
- The proof establishes a≤b before using the natural subtraction b−a.
- Cancellation is by K=2^(a+1)5^e∏Pp>0; positivity follows from primality.
- The10 obstruction declarations follow from the3 bridge declarations and the existing independently checked neutral classifier. No global exponent bound or finiteness assertion is used.
- The no_two_successive_odd_steps theorem actually forbids the two endpoints of a proper composite odd multiplier; it needs no middle solution.
- The base-even, unique-multiplier, no-3-multiplier, pure-power-of-two-base, and two-distinct-odd-prime-divisor obstructions preserve all required cutoff assumptions.

Scope caveat: ExactBalance is an algebraic predicate allowing e=0. Equivalence with a unitary-perfect integer of the displayed factorization additionally requires positive exponents for the2 and5 components. The intended H2 already has a>0,e≥41, so this does not limit its application. No type or scope error was found in the two inspected files.



