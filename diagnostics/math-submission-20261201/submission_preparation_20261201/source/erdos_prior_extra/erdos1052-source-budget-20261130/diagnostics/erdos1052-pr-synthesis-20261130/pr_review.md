# Erdős 1052: external PR audit, 2026-11-30

## Scope

Exact active target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Let (a=v_2(n)), (e=v_5(n)), with five the only repeated odd prime.
The requested conclusion is one absolute upper bound on (a), under the original H2 assumptions.
This review did not find a complete proof of that conclusion. It inspected selected relevant PR metadata, diffs, original Lean statements, and primary literature. Search results are not an exhaustive census.

All GitHub reads were performed on 2026-11-30. No comments, notes, reviews, or changes were posted to other people's repositories.

## Most useful verified source leads

| PR | Observed state | Actual contribution | Limitation |
|---|---|---|---|
| [42923](https://github.com/lefttosolve2/open-math-agents/pull/42923) | merged | Exact parent R3. Odd-divisor cyclotomic blocks give a divisor-count lower bound on the 2-adic budget; four dyadic e-level exclusions and exclusions at 11071,11497,18013. | H1 and H2 remain uniform-bound hypotheses. |
| [108564](https://github.com/lefttosolve2/open-math-agents/pull/108564) | open, not merged; author reports local official-checker success | A five-source prime with a mixed 2,5-smooth successor divides (2^e-1). Covers squarefree odd source using this integer and the remaining primes; bounding the remaining primes bounds e. | Two size bounds are explicitly open. Public status and PR-triggered workflow queries returned empty arrays; author report was not independently replayed here. |
| [107047](https://github.com/lefttosolve2/open-math-agents/pull/107047) | open, not merged; author reports pinned-kernel success | Reduction from individual nonterminal five-source prime bounds to a bound on five allocations. | The exponential product lower bound is H1, not proved inside this PR. |
| [107810](https://github.com/lefttosolve2/open-math-agents/pull/107810) | open, not merged; author cites earlier accepted mathematical proof in #52152 | Finite exact-rational-abundancy supports with boundedly many vertices outside one dyadic prime path; bounded starts plus bounded shorter disjoint path length imply a uniform bound. | Paths have multipliers (2^s), not general 2,5-smooth multipliers. Two-long-path case is not settled. |
| [125185](https://github.com/lefttosolve2/open-math-agents/pull/125185) | open, not merged; author reports local checker success | An exceptional-child branch forces every divisor of a/2 to be 1 or 3 mod 8, and (v_5(2^a+1)=1). | The largest-prime-factor and total-prime-multiplicity bounds on a/2 are still hypotheses. |
| [84495](https://github.com/lefttosolve2/open-math-agents/pull/84495) | merged | Refined exact leaf estimates in the 823-supplies-103 branch; excludes a≥20 when 157 has supplier≥5023; forces397 in remaining cases. | Specialized branch; no full H2 bound. Large diff unavailable from fetch_pr; exact changed filename was verified. |
| [106315](https://github.com/lefttosolve2/open-math-agents/pull/106315) | open, not merged | In far-103-supplier branch, forces397 and997 and excludes15493, with five-seed prime floor20000. | Further two configurations remain open. Large diff unavailable from fetch_pr. |
| [123719](https://github.com/lefttosolve2/open-math-agents/pull/123719) | open, not merged | Reports Mersenne-leaf bound for repeated bases≥7 and 69 finite five-exponent exclusions. | Repeated-five residual still open. Large diff unavailable from fetch_pr. |
| [127167](https://github.com/lefttosolve2/open-math-agents/pull/127167) | open; bot explicitly rejected compilation | Width×depth reduction: number of vertices≤D(L+H). | Both width and height estimates unproved; current submitted code rejected by checker. |
| [70583](https://github.com/lefttosolve2/open-math-agents/pull/70583) | merged | Generic telescoping path-weight theorem; Aurifeuilian split for 19^k181^h core. | Residual source-factor boundedness remains open. |
| [45715](https://github.com/lefttosolve2/open-math-agents/pull/45715) | merged | Excludes fixed core19²181² uniformly, using support partition, Aurifeuilian split, and finite exact interval certificate. | Fixed core result does not settle arbitrary five exponent. |
| [93232](https://github.com/lefttosolve2/open-math-agents/pull/93232) | merged reduction | Finiteness of Frei family reduced to at least two repeated odd primes. | Assumes absence of3; does not apply to general active family. |

A merged reduction is not a proof of its children.

## Exact reusable arithmetic from #108564

Head inspected: `4d6b649628b93f9feb20fc28fb091b399986b85c`, UlteriorAI/open-math-agents.
The fetched diff was reconstructed as `research/pr_review_sources/pr108564.lean`.

1. `five_root_mod_four`: if p is an odd prime, (p\mid5^e+1), and (5\mid p+1), then (p\equiv1\pmod4).
   Proof: (p\equiv-1\pmod5), so p is a square mod5. Quadratic reciprocity makes5 a square modp. Since (5^e=-1) modp, -1 is a square modp.

2. `mixed_five_root_dvd`: if also (p+1=2^v5^w), (w>0), then (p\mid2^e-1).
   The first result gives v=1. If w were odd, (p=2\cdot5^w-1\equiv0\pmod3), impossible since p≠3. Therefore w is even. Raise (2\cdot5^w=1) modp to power e.

3. `five_seed_half_dvd`: if (M=(5^e+1)/2) is squarefree and all remaining odd source primes not dividing (2^e-1) divide B, then (M\mid(2^e-1)B). A remaining prime either has a pure binary successor or an ordinary prime factor of its successor. This dichotomy follows by stripping powers2 and5.

4. `bound_five_exponent`: if those remaining primes are ≤K, then (2^e\le2K!). This is an intentionally weak consequence of the sharper inequality (5^e+1\le2(2^e-1)K!).

The arithmetic lemmas in items1–3 do not require the specific original branch's finite congruence sieve.

## Direct consequence: close the mathematical content of #107047 H1

Define, for e even and positive,
$$
 B_e=\prod_{\substack{p\mid(5^e+1)/2\\p\text{ prime}\\
       \exists r\notin\{2,5\}\text{ prime},\ r\mid p+1}}p.
$$
Assume only the squarefreeness of ((5^e+1)/2), supplied by the unitary balance.

A terminal five-source prime has p+1 supported on2,5. A pure binary successor would make p=3 mod4, while p divides a square plus1 and hence is1mod4. Thus each terminal is mixed, and every such p divides (2^e-1).
Their squarefree product T therefore divides (2^e-1).
As (TB_e=(5^e+1)/2),
$$
2(2^e-1)B_e\ge5^e+1,
\qquad
B_e>\frac12(5/2)^e.
$$
For e=2h this gives
$$
2B_{2h}>(25/4)^h>6^h.
$$
This proves the mathematical H1 in #107047, with stronger numerical constants, without any bound on the number of ordinary primes. Subsequently, the standalone `EvenSeedGrowth.lean` proof of the required weaker inequality, including deriving squarefreeness from the exact balance, passed Lean 4.33.1 with the pinned Mathlib. The official generated-import adapter has not been checked. See `verification.json` for the exact scope and kernel output.

## Additional quantitative terminal bound

For a mixed terminal source write
$$
p=2\cdot5^{2k}-1,\qquad k\ge1,\qquad p\mid5^e+1.
$$
Divide e=2kt+r with0≤r<2k.
Since (2\cdot5^{2k}=1) modp, the source congruence implies (p\mid2^t+5^r).
If t≤4k,
$$
0<2^t+5^r\le16^k+5^{2k-1}<2\cdot5^{2k}-1=p,
$$
a contradiction. Consequently
$$
 e\ge8k^2+2k.
$$
The method is analogous to the terminal bound in the repeated257 discussion of [PR72397](https://github.com/lefttosolve2/open-math-agents/pull/72397); its application and exact constants here were derived during this review.

Let
$$
K=\left\lfloor\frac{\sqrt{1+8e}-1}{8}\right\rfloor.
$$
Distinct terminal primes give distinct k, all at mostK. Their product is bounded by
$$
T<2^K5^{K(K+1)}
$$
if T is nonempty, and T=1 otherwise. Thus for even positive e the safe bound is
$$
 B_e\ge \frac{5^e+1}{2^{K+1}5^{K(K+1)}}.
$$
Asymptotically (log B_e\ge(7/8)e\log5-O(\sqrt e)).
This does not bound e or a: nonterminal source primes and their descendants can still grow.

## #107810 exact scope

Head: `a7c4dcc32c751310835d9e0f06adf4e31b9fc269`, parton69/open-math-agents.
Full text: `research/pr_review_sources/pr107810.lean`.
Theorem `finiteOnePathSupports` allows arbitrary positive integer components outside the distinguished path. The path consists of odd primes satisfying
(p_{i+1}+1=2^{s_i}p_i), (s_i>0).
For prescribed m,N,D>0, the set of finite supports X with exact product
(prod_{p\in X}(1+1/p)=N/D), containing all upper path vertices and at mostm other elements, is finite.
The argument builds a quantitative finite-state gap from rational normalized path masses, then inducts on additional components.
The graph covering theorem uses bounded starts and bounded shorter length of disjoint paths. It leaves two arbitrarily long disjoint paths untreated.
The previous general smooth-ray lemma in our project permits multipliers supported on any fixed finite prime set; that extension must not be attributed to this PR.

## Primary literature and a serious source issue

- S.W.Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly27(4),1989,317–322. Original PDF:
  https://www.fq.math.ca/Scanned/27-5/graham.pdf
  Directly checked the theorem and bottom-up path method. It classifies squarefree odd parts, not arbitrary powers of5.

- T.Maciejewski, arXiv:2605.20475v2:
  https://arxiv.org/html/2605.20475v2
  This paper cannot be used as an unconditional reduction of our problem without repair. Proposition1 uses (p-1\mid p^e+1) for odd e; in fact (p^e+1\equiv2\pmod{p-1}). It also imports a claimed e≤3 bound from an enumeration box that explicitly permits e≤6, and our active e is≥41. Lemma2's assertion that raising exponent targets cannot lower the two-adic cost is false in general: (v_2(3+1)=2), (v_2(3^2+1)=1). These are defects of the supplied arguments; this report does not claim to disprove every isolated theorem in the paper.

## Remaining mathematical obstacle

The newly identified source-prime estimates force a large product of nonterminal roots. They do not force sufficiently large *reciprocal* mass, sufficiently many leaves bounded independently of exponents, or bounded length/width of the forest. Products of very large roots can grow exponentially while their reciprocal sum is negligible. A full H2 proof must use the exact source equations or another global invariant to bridge that gap.

