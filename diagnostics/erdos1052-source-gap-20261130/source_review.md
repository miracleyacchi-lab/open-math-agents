# Erdős 1052: source review aimed at closing the remaining H2

Review time: 2026-11-30, 05:00–05:45 UTC. Read-only review of public PRs and primary literature; no external note, comment, or PR was posted. This is a targeted search, not an exhaustive literature survey.

## Outcome

No verified result found in this review closes
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Several new proofs close other branches. The newest general reductions still explicitly assume a uniform bound for the exponent of 2. The strongest reusable upstream construction theorem remains the neutral-extension classification already extracted and checked in `research_construct/UpstreamNeutralClassification.lean`; it excludes certain chains, not arbitrary unbounded families.

The exact target remains the one in `target_H2.txt`. We have not replaced it with a weaker local prime-factor condition.

Main snapshot retrieved during this review:
`345b62b38d4664107c0a86c0d16699e673d58312`, commit time 2026-11-30T05:39:07Z.
Previous snapshot supplied by the parent was `fedf8b6d92e550c35ee75e17a5615bfaffe8c6ac` at 04:50:24Z.

## 1. Exact quantifiers and local conditions

Write a = v₂(n), e = v₅(n). The target assumes n is unitary perfect and 5 is the unique odd prime whose square divides n. It requires e ≥ 41, a list of excluded residue classes for both a and e, 8 ∤ e, and three excluded prime divisors of e, then asks for one A that bounds a for all such n.

The excluded residue classes already imply 3 ∤ e:

- For odd e, the hypothesis e ≡ 1 (mod 6) excludes 3 | e.
- If e is even and 8 ∤ e, v₂(e) is 1 or 2.
- If also 3 | e and v₂(e)=1, then e ≡ 6 (mod 12), contradicting the d=6 filter.
- If also 3 | e and v₂(e)=2, then e ≡ 12 (mod 24), contradicting the d=12 filter.

Thus a proposed source-exponent theorem must retain at least this extra restriction. A bound for every fixed a is not the requested uniform bound for a. Likewise, finiteness for every fixed e, even if established, would leave a potentially infinite union over e.

## 2. PRs with potentially relevant new content

Searches included `Erdos1052 created:>=2026-11-30T05:00:00Z` and a second search from 05:30Z, plus exact-branch title searches. Generic titles and claimed checks were not treated as mathematical evidence. The saved files in `source_copies/` preserve the actual theorem bodies.

### #138845: certified bound in the 257 branch

PR: https://github.com/lefttosolve2/open-math-agents/pull/138845

Head: `113f83083aff04b7113121f54202df56631c8416`, contributor @hafidh561. The proof itself credits @physbuzz, @Jakeybakeypants, @ayutaz, and @aroth01.

Actual imported target: n unitary perfect; 257 is the unique repeated odd prime; a ≡ 8 (mod 16); v₂₅₇(n) even; 11 | n; conclusion a ≤ A. The final solution chooses A=255. The final proof does not use the a ≡ 8 hypothesis, but it is present in the declared target. Its exponent-floor lemma uses the even exponent of 257.

There is a reusable uniform estimate for terminal primes supported on 2 and a repeated prime z: a dyadic shell cardinality bound and a summable bound for successor-chain weights. The application at z=257 enumerates the possible small support up to 4096 and bounds all unseen tails. This is a real branch bound, but it does not establish the corresponding estimate needed for z=5.

Decoded CI evidence: run 46359098417, job 141649934724; at 2026-11-30T05:30:02.6281655Z the log reports “accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound”.

Files: `source_copies/pr138845.lean`, metadata JSON, CI excerpt; the imported parent target was fetched at base `0610cda41a8ab6c072c5af4fc36dee0d1b7cc571`.

### #138833: finite forest certificate for the fixed 3⁷ branch

PR: https://github.com/lefttosolve2/open-math-agents/pull/138833

Head: `d169815c4f2a81cadc77c3c666f56f71057113d6`, @moussan.

The 10,213-line source contains an actual certificate and final `OMA.solution`, rather than merely a proposed bound. Its branch assumes the unique repeated odd prime is 3, v₃(n)=7, and a highly divisible binary exponent. Earlier results force a=2^t. A large Fermat factor is removed, leaving a support with bounded ternary valuation cost ≤4. A finite successor-tree certificate rules out a narrow rational interval, forcing t≤72 and hence a≤2^72.

At the last check in this review, run 46359173719 / job 141650180594 was still compiling. No accepted verdict was observed. The author reports modular checking but also reports that the monolithic local check hit a memory cap. Therefore this review does not certify the submitted file.

Even if accepted, the fixed cost ≤4 is not available for unrestricted 5^e; transferring the certificate would require a new uniform cost or gap bound.

### #138568 (R42), #139229 (R43): the desired bound remains an assumption

R42 PR: https://github.com/lefttosolve2/open-math-agents/pull/138568

Head `cb5ffde62cafd460eb9b404a574d3c6ef8ca4fe5`, @Cameron-Lyons.

R42 supplies unitary-divisor cardinality, a second-moment product, a telescoping upper estimate, and a Cauchy–Schwarz inequality. Its H2 still has the shape
`∃ A, ∀ n, IsUnitaryPerfect n → 4 ≤ v₂(n) → ... → v₂(n) ≤ A`.
The moment inequalities are extra hypotheses in that H2. The final theorem is `H1 → H2 → Erdos1052.erdos_1052`, not an unconditional proof.

Decoded CI: run 46358107519, job 141646839566; accepted at 05:14:41.1370794Z with standard axioms only. Acceptance certifies the reduction, not H2.

R43 PR: https://github.com/lefttosolve2/open-math-agents/pull/139229

Head `f6355458efe00609843e1c1d71eac06f57732170`, same contributor.

R43 replaces the moment formulas by unitary-divisor hyperbola pairing and convexity inequalities. Again its actual H2 explicitly asks for a uniform a bound, and its `main` assumes H1 and H2. No CI claim is made here because the source type alone settles its relevance.

### #138921: extra-copy divisibility, not a bound

PR: https://github.com/lefttosolve2/open-math-agents/pull/138921

Head `6faf51c271e804e4881eb8da4971898fd396dc81`, @Venkat-RJ.

Let F=1+2^a. If primes p≡2 (mod 3) have even valuation in n, each such prime appearing to odd valuation in F must occur once more in n/F after removing the binary part. The proof establishes simultaneous divisibility by these extra copies. It leaves the parent finiteness problem open and does not supply a global bound. Its source was inspected; CI was not independently audited in this review.

## 3. Classical primary sources and exact scope

### Subbarao–Warren (1966)

M. V. Subbarao and L. J. Warren, “Unitary Perfect Numbers”, Canadian Mathematical Bulletin 9(2), 147–153. DOI: https://doi.org/10.4153/CMB-1966-018-4

Primary PDF:
https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf

Theorems 3 and 4 give finiteness for fixed v₂ and fixed number of distinct prime factors. These are useful endpoint implications, but neither bounds v₂ uniformly. This paper was read during the preceding review. It does not classify the class with the sole repeated odd prime 5.

### Subbarao–Cook–Newberry–Weber (1972)

“On Unitary Perfect Numbers”, Delta 3, 22–26.

Author-hosted primary scan:
https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf

Downloaded and OCR-inspected all five pages; the primary URL is given above; the scan and OCR are not redistributed in the deliverable. Its new Theorem 2 excludes v₂=8,9,10 and exactly six distinct odd prime factors. This extends bounded small cases; it is not a global classification of a repeated-5 branch. The paper also corrects a monotonicity claim from the 1966 paper by requiring componentwise comparison of prime-power components, rather than merely comparison of aggregated factors. This correction does not itself refute the separately established fixed-v₂/fixed-cardinality finiteness theorems.

### Graham (1989)

S. W. Graham, “Unitary Perfect Numbers with Squarefree Odd Part”, Fibonacci Quarterly 27(4), 317–322.

Primary PDF:
https://www.fq.math.ca/Scanned/27-4/graham.pdf

The complete classification is 6,60,87360 when the odd part is squarefree. The proof uses unique successor chains, Mersenne-prime leaves, convergent bounds for chain weights, and finite small-prime casework. This is a genuine global classification, but its squarefree hypothesis excludes the present e≥41 class. Inserting a variable 5^e component introduces an additional source and valuation budget that its theorem does not cover.

### DeBoer (1993)

Jennifer DeBoer, “Non-Existence of Certain Unitary Perfect Numbers”, Pi Mu Epsilon Journal 9(9), 601–606.

Publisher issue PDF:
https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf

Article record:
https://www.jstor.org/stable/24339941

The journal-PDF search index supplies the actual introductory statement: it classifies numbers 2^m·3²·s with the remaining odd part squarefree, giving only 90. This verifies the scope, rather than relying on later references. Full PDF retrieval was blocked (web reader size limit, direct fetch HTTP406), so this review does not claim to have audited the entire six-page proof. It is a fixed 3² result, not arbitrary 3^e or 5^e.

No primary theorem classifying every unitary perfect number with 5 as the unique repeated odd prime was found in these targeted searches. This is a report of the search, not a proof that no such literature exists.

## 4. Why the standard analytic and algebraic tools do not yet close the source condition

### A weak local condition has an elementary unbounded family

If one retains only
“every odd prime divisor of 5^e+1 is 3 or 1 modulo 3” and “8 ∤ e”,
then e is unbounded.

For e=2·3^k,

$$
5^{2\cdot3^k}+1
=26\prod_{j=0}^{k-1}
\left(5^{4\cdot3^j}-5^{2\cdot3^j}+1\right).
$$

Set x=25^{3^j}. Each factor is x²−x+1. It is odd, and since x≡1 (mod3), it is not divisible by3. If a prime q divides it, then x³≡−1 (modq), while x≠−1 (modq), because otherwise q=3. Therefore x has order6 modulo q, giving q≡1 (mod3). The base odd prime13 also has that residue. Exactly the same argument works for e=4·3^k, starting with626=2·313.

**These are not H2 counterexamples.** For k≥1, the e=2·3^k family violates the d=6 filter, and the e=4·3^k family violates d=12. No exact unitary-perfect balance is constructed. This observation only prevents promoting those two weaker local conditions alone into a bound.

### Primitive divisors do not determine the needed mod-3 class

For a primitive divisor q of 5^{2e}−1 lying in 5^e+1, multiplicative order gives ord_q(5)=2e, hence q≡1 (mod2e). When 3∤e this does not force q≡2 (mod3); q≡1 (mod lcm(2e,3)) is fully compatible. Existence or largeness of a primitive divisor alone therefore does not provide the bad-residue divisor needed for this route.

Primary background: C. L. Stewart, “On divisors of Lucas and Lehmer numbers”, Acta Mathematica 211 (2013),291–314; publisher/author archival copy:
https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6781-11511_2013_Article_105.pdf

Its largest-prime-factor estimates concern size, not the particular forbidden residue class needed here. The present review does not infer a stronger distribution statement from them.

### Ford's thin-set theorem is not finiteness or a ready-made plus-one closure theorem

Kevin Ford, “Sieving very thin sets of primes, and Pratt trees with missing primes”, IMRN2014(11),2955–2971, DOI https://doi.org/10.1093/imrn/rnt026.

Author PDF:
https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf

Its actual closure condition is q | p−1, whereas our ordinary-prime successor relation uses q | p+1 with special source vertices. The theorem proves a power-saving counting estimate for a proper minus-one-closed prime set. Even a justified analogue for the plus-one relation would allow an infinite set. A separate argument connecting thinness to the exact multiplicative balance would still be needed.

### Norm and S-unit formulations: quantifier obstacle

An Eisenstein norm formulation can encode split-prime restrictions, but here the allowed prime set is infinite. Standard finiteness theorems for an S-unit equation require a fixed finite S. Neither a norm reformulation nor replacing the target by a finite-prime-support theorem supplies that missing hypothesis. This is an applicability check, not a claim that norm or Diophantine approximation methods can never work.

## 5. The 2026 preprint must not be used to fill the gap

Tom Maciejewski, arXiv:2605.20475v2:
https://arxiv.org/abs/2605.20475v2
https://arxiv.org/html/2605.20475v2

Existence, title and actual v2 text were verified in the preceding review. The abstract explicitly claims bounded-box elimination and a finite undecided frontier, not global finiteness. Its proposed link from arbitrary unitary perfect numbers to “3-Higgs” primes contains an invalid divisibility step in the displayed proof: p−1 does not generally divide p^e+1 for odd e; modulo an odd divisor q of p−1, the latter is2. It also invokes exponent caps not available globally. The detailed audit is in `research_construct/pr_review.md`.

Therefore neither its finite computations nor that structural proposition can be imported as the missing H2 theorem on the present evidence.

## Web retrieval references

These identifiers allow the parent to reopen primary sources before citing them:

- Graham full primary PDF: `turn772987289view2`.
- DeBoer journal PDF indexed statement: `turn228248223search45`; JSTOR article record `turn772987289view1`.
- Subbarao et al.1972 primary scan: `turn772987289view0`; screenshots `turn302415662view0`–`turn302415662view2`; local OCR contains all pages.
- Ford full author PDF: `turn140809558view0`; publisher record `turn810874567search0`.
- Stewart primary archival PDF index: `turn595363871search26`. Direct web-reader open failed due application/octet-stream; this source was not fully audited here.
- Maciejewski primary abstract and HTML: `turn821891525view0`, `turn821891525view1` from the preceding review; current abstract search `turn181981230academia8`.

Negative search results are not cited as mathematical theorems. All positive global-bound claims above are separated from reductions, branch-specific results, and pending CI.

## Addendum: an earlier certified donor inequality worth reusing

A targeted older-PR search found a stronger local result in merged **#86393**:

https://github.com/lefttosolve2/open-math-agents/pull/86393

Head: `0e6ee12f460d6c9af94cfe77fb0dd9f6e5db8fe9`.
Author: @ryouiki.

The actual public theorem is:

```lean
OMA.DirectDonorThree.bound
  {p q k e : ℕ}
  (hp : p.Prime) (hq : 3 ≤ q) (hk : 0 < k) (hke : k ≤ e)
  (hdiv : q^k ∣ p+1) (hsize : 6*q^k ≤ p+1)
  (hback : p ∣ q^e+1) : 3*k < e
```

There are no hidden namespace variables and q need not itself be prime. In the unitary-perfect application, the factor 6 arises because the donor's successor has a factor 2, a positive q-power, and an ordinary odd child. Consequently, for q=5 this improves 2k<e to 3k<e for direct roots with an ordinary child. It does not apply automatically to a terminal prime whose successor has no ordinary child.

The same file proves, for a non-direct path descending from the same q^e source to a donor having an ordinary child, 2k<e and r<q^(e−2k) for every such child r. For q in {3,5,7} it excludes e=2k+1, hence gives 2k+2≤e. These inequalities still depend on e. The final reduction leaves three uniform k-bound hypotheses H1,H2,H3 open; it is not an unconditional bound.

Decoded CI: run46258178939, job141331525576, accepted2026-11-29T11:56:55.1650479Z with only propext, Classical.choice, Quot.sound. Full source, metadata and log excerpt are saved as `source_copies/pr86393.*`.

The newer keyword search also found #108564, which separates non-smooth source primes and uses divisibility by 2^e−1. Its PR description explicitly leaves two uniform size bounds open; it has not been promoted to a checked closure result here.

The unconditional numerical theorem has also been extracted verbatim into `UpstreamDirectDonorBound.lean` with four selective Mathlib imports and no OMA import. Local Lean 4.33.1 compilation succeeded (exit 0), and `#print axioms OMA.DirectDonorThree.bound` reports only propext, Classical.choice, Quot.sound. The original namespace and theorem name are preserved for immediate reuse.


