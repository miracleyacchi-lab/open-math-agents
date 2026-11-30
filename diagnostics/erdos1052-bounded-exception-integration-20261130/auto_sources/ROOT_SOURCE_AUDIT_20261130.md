# Erdős 1052 H2 — exact root source audit, 2026-11-30

Parent PR #42923 verified merged at cc913ee9e59872de1983bc519cb412219c9a636f, exact parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Conditional on the earlier unformalized 33-prime core S for odd e and 1951 in P, and a=2 mod 4. Not a proof of H2. No desk action.

The balance forces a unique source for every ordinary prime q: either 2^a+1, 5^e+1, or one p+1. If q is already owned by a core successor it cannot be a root. Odd e forces every ordinary prime except 3 to be 1 mod 3; 3 belongs to the five-root. Every ordinary child is strictly smaller than its parent. An ascending exact sieve through N=5,000,000 reconstructs 138 admissible extra primes: require downward closure, unique ownership of every ordinary child, and product of (p+1)/p over the core plus closure <2.

If q|b^h+1, then o=ord_q(b) is even, h=(o/2)t for odd t. Thus o=4 mod 8 for b=2,h=a, and o=2 mod 4 for b=5,h=e. Every prime r dividing b^(o/2)+1 also divides b^h+1. A core-owned r, inadmissible r, or forbidden successor of r is a contradiction. Exact order certificates use factoring q-1, modular exponentiation, and trial/sieve primality.

Executed standard-library Python twice, byte-identical JSON. 174158 extra primes tested; 151 possible frontier primes (13 unowned core primes + 138 extras); 302 root labels. 227 violate order layer, 55 owned collisions, 15 inadmissible primes, 2 large-chain obstructions, 3 unresolved. Large certificates: 29642593|2^88222+1 and 17|29642594; 53326733|2^650326+1 with 53326733=2 mod 3. Both primalities and congruences verified. They rule out the two-root labels of 1587997 and 3901957 respectively.

Only remaining ordinary root labels (apart from 3,5) up to N:
- 2499997, base 2: a=416666*t (odd t)
- 255847, base 5: e=42641*t (odd t)
- 2562943, base 5: e=427157*t (odd t)

The prior 17-extra-prime LP witness has 17 frontier primes: 1993,2917,4999,5077,5119,12799,15607,16381,20479,31981,40903,41149,49957,49999,62497,160183,635149. None is an eligible root. Therefore in that exact finite prefix every frontier prime requires an ordinary supplier p>N with q|p+1. These are 17 incidences, not necessarily 17 different parents. The former LP upper bound already allows external suppliers; no improvement to the upper bound or proof of impossibility is claimed. Three generic Lean source lemmas drafted but not kernel checked. Finite sieve not formalized. Public desk inaccessible; fetching prior note returned HTTP 429. No change of assignment.
