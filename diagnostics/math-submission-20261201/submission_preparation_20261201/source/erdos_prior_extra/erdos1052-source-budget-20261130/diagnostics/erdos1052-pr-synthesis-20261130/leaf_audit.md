# Independent audit of the four-leaf exclusion

Date: 2026-11-30. This is a mathematical and exact-computation audit, not Lean kernel acceptance.

The complete earlier proof and its verifier are included in [background/erdos1052_leaf_bound_proof.md](background/erdos1052_leaf_bound_proof.md) and [background/erdos1052_leaf_bound_verify.py](background/erdos1052_leaf_bound_verify.py). References below to the earlier universal source/minus-branch arguments refer to Sections 4–5 of that proof.

## Result

I read the restored `erdos1052_leaf_bound_proof.md` and its complete verifier independently, checked each universal algebraic step, and reran the verifier with `python3 -I -S`. All numerical outputs matched the saved output; the terminal marker was `ERDOS1052_FOUR_LEAF_EXCLUSION_CERTIFICATE_ACCEPTED`.

No flaw was found in the four-leaf argument. In particular:

- Source factors and successor factors have disjoint ordinary-prime occurrences by the exact valuation equation. The resulting finite graph is a forest with unique parents.
- Cutting off primes above an integer B cannot create new leaves below B. Every original leaf gives one upward path, and the first vertex above B has p-1 >= B. Consequently the tail sum <= 2L/B is valid even when paths overlap.
- The graph enumerator rejects repeated ordinary factors and intersecting descendant closures. Every actual prefix survives those filters. Its finite components are disjoint closures, exactly the objects covered by the DFS. The DFS pruning is an upper bound, because each additional component costs at least one leaf.
- Removing the complete ancestor chain of the exceptional prime b preserves all leaves and downward closure of the remaining graph.
- The two Sophie Germain factors have gcd 1, since their difference is a power of 2 and both are odd. Each supplies an ordinary root when v5(2^a+1)=1 and a>=14.
- Four leaves and at least four source roots force exactly four disjoint chains. The arguments forcing the odd exponent parts u and v to be prime use strict odd quotients and the exact squarefree ordinary support, not an assumption about generic values of exponential polynomials.
- The minus-sign branch forces every Q_j=1+2^j(2^d-1), 1<=j<=d, to be prime. The specified proper divisor at j=2^(t+1)-1 is valid whenever d=2^t 3^k and k>=1.
- The plus-sign branch forces q2=(2^(2d)+2^d+4)/20 to be an ordinary prime congruent to 2 modulo 3. The stated mod-25 calculation and lower bound are correct.

The verifier does not by itself prove universal Sections 4–6; those require the algebraic arguments. It does not prove any Lean target.

## New strengthening: three leaves from the binary source alone

Assume the exact unitary balance with 5 the only repeated odd prime, and write a=2u with u odd, u>=7, and 5 not dividing u. Let D be the union of all descendant components rooted at ordinary primes dividing 2^a+1. Then D has at least three terminal leaves.

Proof. The Sophie Germain factors give at least two binary roots. If D had at most two leaves, it would have exactly two roots and every vertex of D would have at most one ordinary child. The same source-factor argument as in the earlier proof shows that u is prime. Put d=(u-1)/2 and z=2^d. The factor not divisible by 5 is a prime R*, and the binary ordinary roots are all 1 modulo 3: their product is (2^a+1)/5, which is 1 modulo 3, while the entire support has at most one prime congruent to 2 modulo 3. Thus d is 0 or 1 modulo 4.

The d=0 modulo 4 case is eliminated by the original universal Q_j argument; it uses only that the binary descendant components are chains.

In the remaining case d=1 modulo 4, primality of z^2+z+1 forces d=3^(2k)=9^k with k>=1. Put x=z(z+1). The binary descendant chain forces

    q0=x+1, q1=x/2+1, q2=(x+4)/20

to be primes. The earlier argument already establishes all their integrality and the exact two- and five-adic valuations needed to force these successors. Since d is odd, z=-1 modulo 3, hence q2=2 modulo 3 and 3 divides q2+1.

Now use one more successor. We have

    q2+1=(x+24)/20.

Because d>=9, v2(x+24)=3, so v2(q2+1)=1. Because d=9^k is 1 or 9 modulo 20, z is 2 or 12 modulo 25, and x+24 is 5 modulo 25. Therefore v5(q2+1)=0. A single-child vertex q2, already having ordinary child 3, would consequently satisfy q2+1=2*3=6 (ordinary multiplicity is one). But q2>=13133. This is impossible.

Therefore D has at least three leaves. This proof does not require the exceptional prime to be 11, a numerical bound on that prime, or a numerical prefix enumeration.

For e>=41 with 8 not dividing e, the five source has at least two distinct ordinary roots. Its descendant components are disjoint from D, so the new lemma immediately gives L>=5 whenever a=2u>=14, u odd, and 5 does not divide u. It still gives no upper bound on a. The other possible exponent cases must not be silently discarded.

## Further strengthening: remove the assumption 5 does not divide u

The parent proposed the following extension; it has been independently verified.

**Theorem.** Under the exact balance, with 5 the only repeated odd prime, if a>=14 and a=2 modulo 4, the descendant forest of the ordinary binary-source roots has at least three terminal leaves. No assumption on divisibility of a/2 by 5 is needed.

Write a=2u, u odd>=7, d=(u-1)/2>=3, and z=2^d. Define

    A_minus=2z^2-2z+1,    A_plus=2z^2+2z+1.

Both Sophie Germain factors have an ordinary prime divisor, without assuming v5(2^a+1)=1. To see this, neither factor can be a power of 5. If A_plus or A_minus were 5^s, then s>0 and

    v2(A_plus-1)=v2(A_minus-1)=d+1,
    v2(5^s-1)=2+v2(s).

For completeness, the second identity needs only repeated squaring: write s=2^r t with t odd. The quotient (5^s-1)/(5^(2^r)-1) is a sum of t odd terms, hence odd. Start with v2(5-1)=2; each squaring multiplies the difference from 1 by 5^(2^j)+1, which is 2 modulo 4 and adds exactly one factor of 2. Thus v2(5^s-1)=2+r. It follows that v2(s)=d-1, hence s>=2^(d-1). But

    5^(2^(d-1)) > A_plus(d) >= A_minus(d)    for every d>=3.

This last inequality has a transparent induction. The base d=3 is 625>145. Its left side squares at the next d, while, writing z=2^d,

    A_plus(d)^2 - A_plus(d+1) = 4z^4+8z^3 > 0.

Thus the two odd, coprime factors each supply an ordinary root. There are at least two binary roots in all cases.

If 5 does not divide u, the preceding independently audited three-leaf argument applies. If 5 divides u, then u/5 is odd, so

    41 | 4^5+1 | 4^u+1 = 2^a+1.

The binary source root 41 has two different ordinary children, 3 and 7, because 41+1=2*3*7. In a finite forest the identity

    leaves = roots + sum_over_nonleaves(child_count-1)

therefore gives at least 2+1=3 binary leaves. This proves the extension.

This is a purely algebraic strengthening. It uses neither the numerical global exclusion of 41 nor the numerical bound on the exceptional prime b. The new theorem is sharp for the known fifth unitary perfect number: its binary-source descendant forest at a=18 has precisely the three leaves 3, 7, 19. The extension remains a mathematical proof, not a Lean-checked theorem.

## All exponent classes: three binary leaves whenever a>=14

The same lower bound extends to the two remaining exponent classes by elementary arguments. The combined statement is:

**Binary-source three-leaf theorem.** Under the exact balance (E), with P a finite set of distinct odd primes excluding 5, for every a>=14 the descendant forest D2 of the ordinary prime factors of 2^a+1 has at least three terminal leaves.

As everywhere in this audit, ordinary squarefreeness, source disjointness, and uniqueness of ordinary parents are consequences of (E). No numerical prime-search bounds occur in this theorem.

### A reusable descending chain

For any odd integer r>=3, put

    M_r = (2^r+1)/3.

This is an odd integer, M_r>1, and 5 does not divide M_r. The last assertion follows because 2^r=-1 modulo 5 would imply r=2 modulo 4, impossible for odd r. For odd r>=5,

    M_r+1 = 4 M_(r-2).

Suppose M_r is a vertex whose entire descending component has no branching. Then the ordinary squarefree restriction forces M_(r-2) to be prime too: it is odd, greater than one, and not divisible by 5, and the right side can have at most one ordinary prime factor to exponent one. Repeating forces M_3=3, reached through M_5=11. Consequently such a chain is impossible whenever 3 is already supplied by a source or already has a different ordinary parent.

### Odd a

Here 3 divides 2^a+1, and 5 does not. Since a>=14, the odd integer M_a=(2^a+1)/3 is greater than one. Ordinary squarefreeness rules out 3 dividing M_a. Thus there are at least two binary roots.

If D2 had at most two leaves, it would have exactly two roots and no branching. Hence M_a would itself be prime, the other root being 3. The descending-chain argument forces 11->3, even though 3 is already a binary source root. This contradicts the ordinary valuation equation. Therefore D2 has at least three leaves.

### a divisible by four

Every binary root p is 1 modulo 8. Indeed, x=2^(a/4) satisfies x^4=-1 modulo p, so x has exact multiplicative order 8 and 8 divides p-1.

Also 5 does not divide 2^a+1, and the binary source is 2 modulo 3. Thus among its prime factors is the unique possible ordinary prime b congruent to 2 modulo 3. This b is a binary root and has ordinary child 3.

The vertex b must have another ordinary child. Otherwise ordinary squarefreeness would give b+1=2^v*5^w*3. Since b=1 modulo 8, v=1, and hence

    b+1=6*5^w=6 modulo 8,

contrary to b+1=2 modulo 8. Here 5^w is 1 or 5 modulo 8, and multiplication by 6 gives 6 in either case.

If there are at least two binary roots, this branch already forces at least three binary leaves. It remains to consider just one binary root. Ordinary squarefreeness and absence of 5 then imply b=2^a+1 itself. Its successor is

    b+1 = 2*(2^(a-1)+1) = 2*3*M_(a-1).

Assuming at most two leaves forces exactly two ordinary children, 3 and the prime M_(a-1), and no further branching. The descending-chain argument now forces another parent 11 of 3, but 3 already has parent b. This contradicts unique ordinary parents. Thus this case also has at least three binary leaves.

Together with the a=2 modulo 4 result above, all exponent classes are covered.

### Consequence for the original H2

For e>=41 and 8 not dividing e, write e=2^s v with s in {0,1,2}, v odd>1. The factor 5^(2^s)+1 has its ordinary root 3, 13, or 313. Its odd quotient in 5^e+1 is greater than one and is coprime to that root, by ordinary squarefreeness. Consequently the five source has at least two distinct ordinary roots and at least two leaves.

The binary and five descendant forests are disjoint. Hence the algebraic binary theorem gives at least 3+2=5 total leaves for every H2 candidate with a>=14. The earlier exact 39-case proof supplies a>=14 under H2. Thus the finite prefix exclusions and the bounds on b are no longer needed to prove the basic conclusion L>=5. They remain useful for the stronger L>=7 and L>=10 conclusions in their respective cases.

This replacement of the main four-leaf case analysis by a source-local algebraic theorem is a mathematical strengthening and simplification. It still supplies no absolute upper bound on a, and it has not been formalized in Lean.

## Connection to the currently investigated PR bridge

PR #107047 H1 is a separate quantitative growth statement for nonterminal roots of the even five source. PR #108564 provides the needed terminal-root divisor lemma. I independently checked the intended bridge mathematically: for e=2h, squarefree M=(25^h+1)/2 and B the product of its prime factors having an ordinary successor, every other prime factor divides 4^h-1; thus M divides (4^h-1)B and 6^h<2B.

The standalone Lean development `research/EvenSeedGrowth.lean` subsequently compiled successfully with Lean 4.33.1 and the session's pinned Mathlib. It proves the full exact-balance implication, including deriving squarefreeness of M. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound` for `Erdos1052Research.even_seed_growth_from_balance`. There are no `sorry` or added axioms. The exact check output is in `research/EvenSeedGrowth.check.log`.

The adapter in `research/EvenSeedGrowthAdapter.lean` imports the official generated OMAReductions target and calls the existing `setup` theorem. That adapter has not yet been checked in the official generated-import environment. The standalone acceptance does not certify official H1 submission, original H2, or any claim of a full solution.
