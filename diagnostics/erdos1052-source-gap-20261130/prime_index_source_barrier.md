# Prime-index five sources: exact exclusion and the remaining obstruction

Date: 2026-11-30. The aim was the full odd-e branch of the literal H2, using the previously forced core and parent locks. **No proof excluding every sufficiently large e or a was obtained.** This note records a general order lemma, a rigorous large-prime cyclotomic example, and the precise limit of an argument based only on Zsigmondy or finitely many source divisors.

## 1. Assumptions retained

The exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

with a,e positive and P a set of primes other than2,5. In the odd-e branch, 3 occurs once as a five-source root. Therefore every other supported prime is1 modulo3, no ordinary successor can supply another3, and each supported ordinary prime has exactly one supplier in the two sources and all successors combined.

The separately proved necessary core is

\[
\{3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499\}.
\]

The already locked child-to-parent pairs include

\[
7\to13\to103,\quad19\to37\to73,\quad31\to61,
\quad79\to157\to313,\quad199\to397.
\]

Here q→p means q divides p+1. We also retain a≡2 modulo4, 3∤a, 5∤a, and that every prime divisor r of odd e is1 modulo6. The proof of the forced core itself is not repeated here.

## 2. Exact order of every prime factor at a prime index

Let r≥5 be prime and put

\[
Q_r=\Phi_{2r}(5)=\frac{5^r+1}{6}.
\]

**Lemma.** Every prime p dividing Q_r has ord_p(5)=2r.

Proof: Q_r is odd and not divisible by5. Also 3∤Q_r: the alternating expression for Φ_(2r)(5), reduced modulo3, is r modulo3, and r≠3. Since 5^r≡−1 modulo p, the order divides2r but does not divide r. As r is prime it is either2 or2r. Order2 would imply p∣5+1 and hence p=3, which has already been excluded. Thus the order is2r.

If r divides an eligible odd e, Q_r divides5^e+1. Therefore all its prime factors are ordinary supported primes, are1 modulo3, and the lemma strengthens their congruence to

\[
\boxed{p\equiv1\pmod{6r}.}
\tag{1}
\]

They are distinct, because the ordinary support is squarefree. Also5 is a cube modulo each such p: p−1 is a multiple of6r, so5^((p−1)/3)=1. These are necessary conditions, not contradictions.

At a prime index, the existence of a primitive prime divisor is already a consequence of Q_r>1 and the elementary order lemma. Invoking Zsigmondy does not by itself produce a second root, a root in a forbidden successor class, or a collision deeper in the closure.

## 3. A cyclotomic source can have only one ordinary root

For r=67,

\[
Q_{67}=11293772630057337854244300009061892827351888021
\tag{2}
\]

is prime. This is not a probable-prime assertion. The exact audit supplies a full Lucas certificate with base2 and the complete factorization

\[
\begin{split}
Q_{67}-1={}&2^2\cdot3\cdot5\cdot7\cdot23\cdot31\cdot67\cdot199\cdot5281\\
&\cdot12207031\cdot595123\cdot190771747\cdot386478495679.
\end{split}
\]

Every displayed factor is proved prime by exhaustive trial division. Integer arithmetic verifies

\[
2^{Q_{67}-1}\equiv1\pmod{Q_{67}},
\qquad
\gcd\bigl(2^{(Q_{67}-1)/q}-1,Q_{67}\bigr)=1
\]

for every prime q dividing Q_(67)−1.

For completeness, the certificate criterion follows as follows. For any prime l dividing Q_(67), these congruences imply that the order of2 modulo l contains the full q-adic power of every q dividing Q_(67)−1. Thus Q_(67)−1 divides that order, which divides l−1. Hence l≥Q_(67), and l dividing Q_(67) forces equality, proving primality.

Therefore 5^67+1 has exactly the prime factors2,3,Q_(67). It has only **one** primitive ordinary root. That root satisfies (1), and r=67 passes all the original e-side congruence and divisibility filters. No other member of the forced core divides5^67+1, and no locked core child divides Q_(67)+1.

Nevertheless the source is impossible, because a deeper collision is forced:

\[
Q_{67}\longrightarrow7717\longrightarrow17\longrightarrow3,
\]

where the arrows now indicate downward successor expansion. Indeed

\[
7717\mid Q_{67}+1,\qquad
7717+1=2\cdot17\cdot227,\qquad17+1=2\cdot3^2.
\]

The intermediate numbers7717,17,227 are all prime. The five source already contains3, so the forced visit through17 contradicts its allowed ordinary multiplicity. It follows that **every odd e divisible by67 is excluded**, regardless of a or the other prime factors. This is an additional exact exclusion, not a bound on all e.

This example demonstrates two distinct points: a prime-index cyclotomic source need not have multiple primitive roots, and the source's squarefreeness, root congruences, and immediate compatibility with the fixed parent locks do not settle its full closure. The deeper expansion is essential even in a single-root case.

## 4. Why a finite list of forbidden source primes cannot close the branch

Fix an ordinary prime p≠3. If p divides Q_r for a prime r≥5, the order lemma forces

\[
r=\frac{\operatorname{ord}_p(5)}2.
\]

Thus one fixed p can divide Q_r for **at most one** prime index r. A finite set W of forbidden source primes can exclude only finitely many prime indices this way. In particular, no finite enlargement of a list of fixed bad root divisors can guarantee a source collision for every prime r≡1 modulo6.

This statement is about direct root-divisor witnesses. It does not rule out a genuinely uniform theorem that forces some varying primitive root's entire closure into a fixed forbidden child, or a global abundance argument. Those require an additional mathematical principle. Simply adding more fixed-order witnesses or quoting primitive-divisor existence does not supply it.

The same limitation applies to a finite list of fixed complete descent witnesses. Each has a fixed top prime, hence at most one prime index. A uniform closure proof must control unbounded top primes, unbounded descent depth or multipliers, or a suitable global aggregate.

## 5. A compatible primitive root shows why one-root eligibility fails

The parallel exact audit found

\[
r=2727695701,\qquad p=16366174207=6r+1,
\]

with both numbers prime and5^r≡−1 modulo p. The complete descent

\[
p\to1951\to61\to31
\]

has successor multipliers2^23,2^5,2, followed by31+1=2^5. It is compatible with the forced core and the locked parent of31. The prime index passes every original e-side filter.

These facts are independently recorded in `compatible_root_candidate.json` by the rigidity investigation. They are **not an actual solution**: all other factors of5^r+1, the complete binary source, and the exact stopping budgets have not been supplied. They do exclude the proposed shortcut that every eligible primitive root must individually hit a forbidden core edge.

Combining this with §3 leaves a precise obligation for a global proof: show that the **entire collection** of roots and descendants of Q_r must fail, even when individual roots satisfy all known order conditions and core constraints. No theorem accomplishing that for every prime index was obtained in this investigation.

## 6. Proof and computation boundary

`prime_index_source_audit.py` is self-contained. It uses exact modular exponentiation, integer products, gcd, and exhaustive trial division; it uses no probabilistic primality test or unproved prime assumption. The generated JSON includes the full large-prime certificate and the collision witness.

The exponent-67 exclusion was subsequently formalized. `PrimeIndex67Certificate.lean` proves the displayed 45-digit number prime using Mathlib's Lucas criterion, recursive certificates for its required factors, and kernel-checked modular exponentiation. `PrimeIndex67Exclusion.lean` imports this proved primality fact and the unchanged exact-balance definitions, and proves both

```lean
Erdos1052PrimeIndex67.odd_five_exponent_not_dvd_67
  {a e : ℕ} {P : Finset ℕ}
  (hP : OrdinarySupport P) (hE : ExactBalance a e P)
  (he : Odd e) : ¬ 67 ∣ e

Erdos1052PrimeIndex67.five_exponent_mod_134_ne_67
  {a e : ℕ} {P : Finset ℕ}
  (hP : OrdinarySupport P) (hE : ExactBalance a e P) : e % 134 ≠ 67
```

The support-product squarefreeness and the impossibility of 17 in the support are also proved in that file, so no closure or collision assumption replaces the original exact balance. Local Lean 4.33.1 accepted the files with only `propext`, `Classical.choice`, and `Quot.sound`. The fresh-build transcript is in `verification.json`. No `sorry`, `native_decide`, or extra axiom is used. The mathematical order lemma for arbitrary prime indices in Section 2 and the Matveev argument in the separate note are not claimed to be formalized by these files.

No finite search in this note is used to conclude that a source property holds for all exponents. The original H2 remains open after this result, and no counterexample to it is asserted.
