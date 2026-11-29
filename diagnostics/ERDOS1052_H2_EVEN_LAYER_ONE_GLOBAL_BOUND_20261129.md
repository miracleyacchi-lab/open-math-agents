# Erdős 1052 H2 — even-five-exponent layer one, bounded exceptional prime
2026-11-29 JST. Original H2 is NOT solved. Current upstream parent blob
bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 was read directly from main;
PR #42923 merged (cc913ee9e59872de1983bc519cb412219c9a636f). The assigned problem, including e>=41,
8 not dividing e, and the other hypotheses, is unchanged. Public exact
H2 page inaccessible to the web reader; no authenticated desk action.

## Universal mathematical result, supported by exact arithmetic (not yet fully Lean formalized)

For the genuine balance
(2^a+1)(5^e+1) product_{p in P}(p+1) = 2^(a+1)5^e product_{p in P}p,
where P is a finite set of primes excluding 2 and 5, assume a>=18,
e>=41 and e=2 mod 4. Then:
1. a=2 mod 4;
2. exactly one ordinary support prime b is 2 mod 3;
3. b belongs to {11,23,29,47,59}.
These are necessary conditions without any upper cutoff on a or e.
In particular a is uniformly bounded by 17 in the excluded parity
classes (odd a or 4 dividing a) in this even-e layer. The remaining
a=2 mod 4 class is not bounded above by this result.

## Proof of the exceptional-prime bound

The merged parent FiveSupport.simple_prime and no_nine imply that each
ordinary prime occurs at most once on the whole left side, and every
ordinary prime dividing it belongs to P. Consequently at most one
ordinary support prime is 2 mod 3 (parent no_pair_bad). Since
e=2*t with t odd, 13 divides 5^e+1. Thus 13 belongs to P, and no p
in P can have 13 dividing p+1. In the successor graph p -> q for
ordinary q dividing p+1, each vertex has at most one incoming edge,
and edges strictly decrease primes.

If b (the unique prime 2 mod 3) exists, 3 divides b+1 and is in P.
Choose the edge b -> 3 and the entire unique chain of predecessors
above b as selected edges. This is a finite chain because the graph
is acyclic. For other non-leaf vertices choose their smallest ordinary
child. If b is absent, 3 is isolated whenever present. All selected
edges partition the support into disjoint finite paths, ending at
distinct original leaves. Apart from the special path ending at 3,
every vertex is 1 mod 3. Crucially, no vertex on an ordinary path
has 3 or b as a child: their incoming edges, if any, are on the
special chain. This justifies excluding 3 and b even among the
*unselected* children of an ordinary-path vertex. This construction
does NOT assume the smallest-child rule on the special path.

Write f(q)=(q+1)/q and B(q)=(q+1)/(q-1). For every reverse-path step
p>=2q-1 we have f(q)B(p)<=B(q), so induction bounds any finite
path beginning at q by B(q). The special path contributes at most
(4/3)B(b) if b exists, or at most 4/3 otherwise.
The remaining ordinary paths begin at distinct smooth leaves
q=2^u 5^v-1, u>=1,v>=0, q prime and q=1 mod3.

For ordinary paths the selected predecessor has p=kq-1, k=2 mod6;
q cannot divide k; each ordinary prime factor of k is 1 mod3,
strictly larger than q, and occurs once. Forbid every p for which
13 divides p+1. If q=13 the reverse path must terminate, because
13 is already supplied by the five-component. (The same rule applies
to any ordinary child of b, when b is fixed, since its only predecessor
is b on the special path, not on this ordinary path.)

Use K=160, D=7, C=10^6. For q<=C and positive depth, compute
f(q)*max(B(Kq-1), recursively computed admissible predecessor bounds
for k=2,8,...<K). The first term safely covers both stopping and
every k>=K. At depth zero or q>C use B(q). At a forbidden vertex
use 1 (it cannot occur); at q already supplied by a source or special
vertex use f(q). Each recursive result is checked <=B(q).
The enumeration covers u=1..17,v=0..8 with 31 eligible smooth leaves.
For all omitted pairs use the previous geometric estimate:
sum(B(2^u5^v-1)-1) <= S=5/2^17+1/5^8=2084197/51200000000.
Indeed B(x-1)-1=2/(x-2)<=4/x for x>=4. Every finite tail product
is <=1/(1-S) by expansion into elementary symmetric terms.
Multiply the enumerated path bounds, tail factor, 4/3, and
(1+2^-18)(1+5^-41). Thus the resulting U covers arbitrary
a>=18,e>=41 without any support cutoff, and excludes only the extra
factors of a possible special path above 3.

The actual exact rational comparisons give
U = 1.981911110652... <2,
U*B(221) = 1.999928484385... <2.
All printed decimals are truncated; the full exact rational
numerators/denominators and strict integer comparisons are in JSON.
Thus b must exist, and b<=220. Enumerate by trial division all primes
b between 7 and 220 with b=2 mod3, 9 not dividing b+1,
13 not dividing b+1, and all ordinary factors of b+1 squarefree and
1 mod3 except 3. The parent closure/no_pair_bad rules justify the
last condition. This yields eleven primes:
11,23,29,41,47,59,83,113,149,167,191.

## Six further exclusions

If b has a good ordinary child q, then q's only predecessor is b,
already on the special path. On all ordinary paths treat q as
already supplied and forbid any good predecessor of q.
Moreover the first predecessor r of b on its special path, if it
exists, is good, and r=k*b-1 implies k=4 mod6. Thus the contribution
above 3 is at most f(b)*B(4b-1), by the generic telescoping argument,
including when no predecessor exists. For b=149 the candidate
4b-1=595 is composite, so the first possible k is at least 10.
The code recomputes all 11 bounds, enforcing the additional blocked
children; six full abundance majorants are strictly below 2:

b=41: 1.908506995442...
b=83: 1.873806868253...
b=113: 1.927069978627...
b=149: 1.997894264770...
b=167: 1.856925725295...
b=191: 1.997516709948...

The five remaining candidates are exactly the five not excluded by
these bounds, NOT asserted to occur in a real unitary-perfect number.

## Proof that a=2 mod4

If a is odd, then 3 divides 2^a+1 as well as b+1, contradicting
no_nine. Hence a is even.
If 4 divides a, then 2^a+1 is odd, is 2 mod3 and 2 mod5.
The parent FiveExponent.prime_mod_three gives a prime q=2 mod3
dividing 2^a+1; q cannot be 2 or 5. It belongs to P, so q=b.
But for each of the eleven preliminary candidate primes q the exact
certificate supplies an odd m with 2^(4*m)=1 mod q.
For a=4*t, if q divides 2^a+1 then raising 2^a=-1 mod q to
the odd power m gives -1=2^(4*t*m)=1 mod q, impossible for q>2.
This proves 4 does not divide a, even before the six refinements.
Thus a=2 mod4.

## Reproduction and verification boundary

- diagnostics/erdos1052_even_layer_one_bound.js
- diagnostics/erdos1052_even_layer_one_bound_result.json
- diagnostics/Erdos1052EvenLayerOne.lean
- diagnostics/check_erdos1052_even_layer_one_pinned.sh

Run node diagnostics/erdos1052_even_layer_one_bound.js. The actual
BigInt computation used 3057 distinct exact trial-division primality
tests and 7707 memoized path nodes; all assertions passed. Independent
Python Fraction calculations also checked the root-13 bound and
the refined special-path estimates. The e=4 mod8 source-313
calculation gives 2.002723695750... even without a bad prime, so
it is not a contradiction and that layer remains open.

The five new Lean declarations are candidates, including the
conditional parity conclusion from an explicit eleven-prime
classification premise. This file does not yet formalize the
analytic path-cover, tail bound, or the classification itself.
No Lean/lake executable was available in this run: no new kernel
acceptance is claimed, no new axioms or sorry inserted. The official
H2 uniform bound still lacks a proof. No change of assignment,
submission or release. Further work: exploit the five exceptional
primes and their source/predecessor restrictions to bound a in the
remaining even layer, and address e=4 mod8 and odd e separately.
