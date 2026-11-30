# Erdős 1052 — critical-prefix resolution (2026-11-30)

Research only. Original H2 remains open. The unchanged target is Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Prior checked results K19/K20/K25/K29/K30 in the shared ledger are used, not re-counted. Baseline phase9: 378456cea23de1fc2c0374bb6c5925e84e9a35de (66 Lean files, 293 distinct audited declarations).

## M: stronger stopping certificates for pure rays

Assume positive a,e and the exact balance for a finite set P of distinct ordinary primes (other than 2,5). Each ordinary divisor of p+1 has exactly one supplier. A critical vertex is a leaf, a branch, or an internal vertex with smooth multiplier other than 2. The other vertices have exactly one child c and p+1=2c.

A pure upward ray from b has q_j=2^j(b-1)+1. If an odd prime r divides b+1, then q_j=1-2^(j+1) modulo r. At j=ord_r(2)-1>=1 the term is a proper multiple of r. Thus the ray permits at most ord_r(2)-2 edges. In particular 5|(b+1) gives at most two edges; for a Mersenne prime b=2^h-1 the self-modulus obstruction at j=h permits at most h-1 edges.

If b is critical and b<=H, the pure stretch is at most floor((H+1)/4): a 5-bearing b has at most 2 edges, a pure leaf has h-1<=2^(h-2), and an internal critical b with no factor 5 has an ordinary child r<=(b+1)/4 (a multiplier >=4 or at least two children). The endpoint is at most C(H)=1+(H-1)2^floor((H+1)/4).

## M: next critical event without bounds on L,K

For the actual complete prefix S=P intersect [1,H], compute roots Rset, u=sum v2(p+1), v=sum v5(p+1). By K29, F(S)=2^u5^v/prod(Rset). Enumerate finite pure rays from each root b, stopping at certified compositeness, the excluded prime 5, or a proposed new vertex <=H. The last obstruction is valid for a complete prefix root. The self-modulus guarantees finite termination; allowing unproved candidates or incompatible ray combinations is a safe relaxation.

If (H,U] has no critical vertex, each new vertex descends by unary multiplier-2 edges to an old prefix root. Hence the enlarged prefix is covered by the finite choices of lengths j_b. Its abundance is B/R=2^(u+sum j_b)5^v/prod_b q_(j_b). Discard choices B/R>=2.

For z=2^a or 5^e, t(z)=2z/(z+1) increases. For a retained choice, t(z)>B/R iff (2R-B)z>B. The least power of the relevant base satisfying this strict inequality and the lower exponent bounds (a>=u+sum j_b, e>=v and optionally e>=41) gives the exact positive minimum gap for that choice. Let delta be the minimum over both bases and all retained choices.

K25 gives F(P)-F(P intersect [1,2^m]) <= [4(m+1)^2+8]/2^m. Both t(2^a),t(5^e) exceed F(P). If max(a,e)>=m, at least one target exceeds F(P) by at most 2/2^m. Thus choosing m with 2^m>H and [4(m+1)^2+10]/2^m<delta forces a critical vertex in (H,2^m]. This uses no total leaf or exception bound.

For an unbounded-exponent sequence, take a diagonal subsequence on prime membership. At every fixed H the prefix stabilizes and its computed cutoff is fixed. The limiting support must therefore have a critical vertex above every H. Since a finite descendant-closed prefix has at most as many branch vertices as leaves, the limit has infinitely many leaves or infinitely many internal exceptions. This is a local-limit necessary condition, not a contradiction.

## M: conditional sharpening of the existing cap

Under L<=L0 and K<=K0, L0>=1, define H_0=2, H_(i+1)=(16L0+9) C(H_i)^(2L0). With no critical vertex in (H,U], every vertex <=U is <=C(H); its prefix root product is <=C(H)^L0. The bounded-leaf tail <=4L0/U and K30's root gap >=1/(4R^2), together with a source error <=2/U when max(a,e)>=ceil(log2 U), force a critical event for U=H_(i+1). In original H2 there are at least two roots (K08/K09), so at most 2L0+K0-2 critical vertices. Consequently max(a,e)<ceil(log2 H_(2L0+K0-1)). This is conditional and paper-proved, not a new unconditional bound.

## C: exact computations

    python critical_resolution.py conditional_inputs.json > result.json
    python verify_certificate.py result.json conditional_inputs.json

Executed using standard-library integer/Fraction arithmetic; independent verifier accepted 6865 eligible critical starts <=100000, 69 conditional branches and 11 genuine control cutoffs (a,e)=(18,4). 37446 discrete-gap regression cases; reruns and JSON/archive input forms yielded identical result bytes. Generic endpoint caps for H=100,1000,10000,100000: 313,3313,109441,1334881. Maximum pure edge counts: 2,2,4,6.

The 68-prime complete prefix at H=227903678 is conditional on the earlier derivation. Its 27 root rays all stop immediately; it already has 50 critical vertices, m=40 forces the next critical vertex. Of the 69 conditional one-prime extensions, 57 have only the zero-length pure choice; 12 have additional choices. There are 83 total length choices, 82 retained. The particular extension containing both 255948799 and its pure parent 511897597 is impossible (exact abundance >2). This eliminates an extension, NOT the whole 255948799 branch. Thus 58 branches require the next new vertex to be critical; the others permit at most two consecutive pure edges. m ranges from 40 to 44; no original branch newly closed.

All four published source/input blobs match the executed/local candidate files. Local result.json SHA256 90c194529ef15d01e14d1b58df75d35655dc866ca85a28617f92c30074f0d118. The full result and longer report are in critical_resolution_20261130.zip supplied in the conversation. Regenerate the result using the public scripts.

## P: Lean status and unresolved scope

Erdos1052CriticalResolution.lean has eight arithmetic lemma candidates, no added axioms or placeholders. No Lean/lake or pinned Mathlib available in this execution environment; no kernel run. Actual-forest lifting, finite-enumeration proof, and recurrence are paper proofs. Do not add these declarations to 293. No official H2 submission, beat, note, or lease operation.

Next: derive source restrictions preventing infinitely many critical events in the limiting support. Do not treat finite resolution of each event, or the conditional explicit recurrence, as proof of termination or of H2.
