# Primary literature and PR review for the one-solution bound

Date: 2026-11-30. Read-only review. Baseline research commit:
`082df12d6fe3fd5da4499e059466fda963c3548e`.

## Scope and conclusion

Target:
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

The quantifiers require one constant A for every full solution with the
original H2 assumptions, including unbounded e. The full balance is

$$
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.
$$

I found no proof of this absolute bound or an unconditional uniform source-cost
inequality in the reviewed material. This is a scoped search result, not a claim
that every PR has been inspected. Several useful finite-chain and finite-support
lemmas exist; their dependence on fixed parameters prevents them from closing H2.

The classical papers already use a genuine single-solution contradiction:
they bound the product of all local abundance factors below the required value.
Their success depends on a restricted terminal-prime class or a fixed budget at
the repeated odd prime. The latter is precisely what is absent for arbitrary e.

## Repository snapshot and inspection boundary

At review time upstream main was
`b31ce4ee79a7b6ce1ebf2ed67eeaeda6c8e9d0ea`
(commit timestamp 2026-11-30T07:07:50Z). The exact
`proofs/<target>.lean` path returned 404 at that pinned commit. The parent R3
reduction existed and retained the same H2 definition. Own main was
`2c51b93c40315f0d44015065a3363a1ce9b3503f`.

I inspected the latest own PR collection and targeted upstream searches for the
target identifier, boundedness and Erdos1052. GitHub's long dotted-identifier
search also returns neighbouring branches. A merged reduction or a checked
`H1 → H2 → parent` theorem does not prove its remaining hypotheses.

| PR | Observed status | Relevant mathematical content | Limitation here |
|---|---|---|---|
| [own #50](https://github.com/miracleyacchi-lab/open-math-agents/pull/50) | Open, updated Nov 29 14:58 UTC | Full-balance source bound v5(2^a+1)≤2 | Already known in this research; does not bound total 5-inflow from P |
| [upstream #95038](https://github.com/lefttosolve2/open-math-agents/pull/95038) | Merged Nov 30 06:11 UTC | Finite weighted-prime-path obstruction; large marked endpoint forces an extra large child when the repeated core is fixed | Path start, endpoint cofactor, and odd weight are fixed parameters; remaining hypotheses are open |
| [upstream #128716](https://github.com/lefttosolve2/open-math-agents/pull/128716) | Open | Small-prime part of 2^a+1 divides a fixed constant times a | Absolute bound additionally assumes uniform polynomial prime size and bounded large-prime multiplicity |
| [upstream #137114](https://github.com/lefttosolve2/open-math-agents/pull/137114) | Open | Dickson argument gives a reciprocal-product gap for fixed support cardinality | Cardinality bound is a hypothesis, not proved for H2 |
| [upstream #111974](https://github.com/lefttosolve2/open-math-agents/pull/111974) | Open | Odd-component count is at most the available 2-adic budget; unitary divisibility | Bound grows with a |
| [upstream #95207](https://github.com/lefttosolve2/open-math-agents/pull/95207) | Merged | Structural reduction on the neighbouring 8-divides-e branch | Leaves a global core hypothesis; is not the present not-8-divides-e H2 |
| [upstream #141271](https://github.com/lefttosolve2/open-math-agents/pull/141271) | Open | Smallest simple odd prime is Mersenne | A terminal-prime lemma, not a uniform total-cost bound |

Additional inspected PR descriptions: #141771 gives finite exponent exclusions;
#115524 refines a repeated-prime-11 support classification and explicitly leaves
its uniform gap estimates open; #131372 is a reduction using bounded recurring
divisors and escaping cofactors. None supplies the missing general implication.
The first seven rows above were read at source level, not accepted merely from
their PR descriptions. No independent Lean compilation of these imported PR
snapshots was performed in this review.

## Useful finite-chain theorem in #95038

The saved source has theorem `bounded_odd_weight_affine_endpoint`. Its
mathematical statement is:

For fixed natural p0,d,B,W, with d,B>0, there is K such that any finite prime path
p_0,...,p_L satisfying

$$
p_0\le p0,\qquad
p_i>2,\qquad
p_{i+1}+1=2^{j_i}w_i p_i,\qquad
j_i,w_i>0,
$$
$$
\prod_{i<L}w_i\le W,\qquad d p_L=2^b+B
$$

has b≤K. The lemma itself only needs positive weights; its forest application
uses odd weights.

Its proof reduces to bounded integer remainders. A bounded remainder state
determines its dyadic transition. Repetition would produce a periodic prime path
modulo an earlier prime, forcing a later prime to be divisible by that earlier,
strictly smaller prime. This is a finite, single-path obstruction.

In the full-balance application, uniqueness makes the path's odd weight divide
the fixed repeated core times the product of small extra children. Consequently,
a large endpoint must acquire a large extra child.

### Independent application audit

For our family the repeated core is 5^e, not fixed. A path weight can contain
5^T with T unbounded. Its initial mixed leaf and the complementary factor d of
the binary source can also vary. Applying the theorem separately to each choice
produces K(p0,d,B,W), not one K for all full solutions.

A useful application would therefore require an independently proved
source-complete rule forcing one marked path to have bounded initial prime,
bounded endpoint cofactor, and bounded odd weight. The source-bound c≤2 alone
does not bound the 5-weight on its descendant edges. Treating it as such would
confuse root valuation with total internal valuation.

## Other reusable PR lemmas

In #128716, for a>0, d dividing 2^a+1, and every prime factor of d at most K,

$$
d\mid (2^{2K!}-1)a.
$$

The proof uses Fermat and lifting-the-exponent. If all prime factors of 2^a+1
are at most a^E, and their multiplicity above a fixed cutoff is at most M, the
source is polynomially bounded in a, contradicting exponential growth.
Those two uniform hypotheses remain assumptions.

Independent audit: in our squarefree-ordinary-prime setting, c≤2 already bounds
the small-prime part by
$$
25\prod_{\substack{p\le K\\p\text{ prime},\ p\ne2,5}}p.
$$
Thus its new input does not overcome the number or size of large source roots.

#137114 proves, for fixed A>0,B,m, boundedness of x in
$$
(x+1)A\prod_{p\in S}(p+1)=xB\prod_{p\in S}p,\quad |S|\le m,\quad p>0.
$$
Dickson's lemma gives a strict maximum below B/A among reciprocal products.
This matches the already established bounded-support route. It does not turn
the existing |P|≤a bound into an absolute bound.

## Graham: a genuinely global proof, with a restricted terminal class

Primary source: S. W. Graham,
[Unitary Perfect Numbers with Squarefree Odd Part](https://www.fq.math.ca/Scanned/27-5/graham.pdf),
Fibonacci Quarterly 27 (1989), 317–322;
[DOI](https://doi.org/10.1080/00150517.1989.12429544).

Graham classifies the squarefree odd-part case as 6, 60 and 87360. Every terminal
ordinary prime is Mersenne. Ordering terminal primes partitions the support into
subsets of their ancestor chains, avoiding duplicate counting. A chain from q
has abundance at most (q+1)/(q−1). The Mersenne terminal class gives a convergent
and sufficiently small tail after treating the small primes and source residue
classes. The total then falls below 2.

Independent transfer audit: with stopping primes 2 and 5, terminal ordinary
primes instead have the form 2^h5^t−1. The same chain covering remains valid,
but the old Mersenne-only majorant does not bound the new terminal class. Nor
does abundance measure 5-adic charge: a large terminal prime may consume a large
t while contributing only 1+1/p. One must reprove a strict global product bound
for the enlarged class under full-source compatibility. No such bound has been
established here.

## DeBoer: fixed repeated budget, not arbitrary exponent

Primary source: Jennifer DeBoer,
[Non-Existence of Certain Unitary Perfect Numbers](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf),
Pi Mu Epsilon Journal 9 (1993), 601–606;
[publisher issue record](https://www.jstor.org/stable/i24336917).

The theorem permits repeated odd part 3² and gives only 90. Its source 3²+1=10
forces the simple prime 5. Thus another factor of 5 is forbidden, while 5+1 uses
one of the two available factors of 3. Congruence arguments reduce to an
8-divisible binary exponent; one exceptional non-Mersenne chain and the
Mersenne-chain tail then give a strict total bound.

I checked the final rational bound independently:
$$
\frac{257}{256}\frac43\frac{114}{113}\frac43\frac{16}{15}\frac{48}{47}
=\frac{156256}{79665}<2,
\qquad
2-\frac{156256}{79665}=\frac{3074}{79665}.
$$
The indexed PDF OCR corrupts its last factor as 48/84 in one formula; the
preceding geometric-series derivation gives 48/47, matching 1.9614....

Independent transfer audit: fixing 3² limits exceptional inflow globally.
Allowing 5^e with unbounded e removes that uniform limitation. Exchanging the
prime 3 for 5 while keeping the fixed-budget step would be invalid. The useful
model is the *mechanism*: an a-independent bound on exceptional flow followed
by a strict abundance gap. The missing first part is not supplied by this paper.

## What would constitute real progress from these inputs

The classical method could close our target if one proved, for every complete
H2 support, an absolute C satisfying
$$
\prod_{p\in P}(1+1/p)\le C,\qquad C(1+5^{-41})<2.
$$
Indeed the full balance would imply
$$
2\le (1+2^{-a})C(1+5^{-41}),
$$
which gives an explicit absolute bound on a. This is a sufficient route, not a
claim that such a C has been proved or even that this particular strong
inequality is the best attainable one.

The path method could close it if one established the bounded-parameter marked
path described above. Existing counts, finite exclusions and fixed-e limits do
not supply that step.

These are single-solution routes. The review identifies their unproved
coercive input; it does not replace that input by a finite search, a limiting
classification or a PR's merged status.

## Excluded external bridge

`research_single_solution/external_source_check.md` was read first.
Maciejewski arXiv:2605.20475v2 Proposition 1's displayed argument uses an invalid
p−1 divisibility step. For example, 6 does not divide 7+1. No p−1-closure theorem
or bounded-box exponent cap from that argument is used here. This is a rejection
of a specific proof bridge, not a claim that all separately stated results in
the paper are false.

## Reproducibility

Saved source snapshots and exact PR heads are recorded in
`literature_sources/review_metadata.json`.
The snapshots are reading copies, not newly checked proofs of H2.

