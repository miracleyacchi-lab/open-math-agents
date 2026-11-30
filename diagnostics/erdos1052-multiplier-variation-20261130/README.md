# Erdős 1052 — multiplier variation criterion (2026-11-30)

Research only. Original H2 remains open; target unchanged:
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.
Prior commit 7785b505e07ae064c33a03d7256d3a69cb2311aa; use the checked exact forest, prefix rational gap and tail lemmas in the common ledger (K19/K20/K25/K29/K30), not new checked counts.

## Definitions and theorem (paper proof)

Assume the original positive-exponent ExactData balance
(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p,
where P is a finite set of distinct primes other than 2,5. Use all ordinary prime factors of p+1 as children. The forest has unique parentage and complete child closure. Put M(p)=2^h(p)5^t(p), h=v2(p+1), t=v5(p+1); L=leaves, B=branch vertices, r=roots, K=internal vertices with M!=2 (existing statistic). A unary vertex has exactly one ordinary child.

Define J to count unary p whose child q is unary and M(p)!=M(q). A variation-critical vertex is a leaf, branch, unary vertex with nonunary child, or changed unary vertex. Its count C satisfies
J<=2K, B+r<=L, C<=2(L+B)+J<=4L-2r+J.
The first inequality follows because each changed edge touches a non-2 vertex, and every unary vertex has at most two incident unary edges. Unary parents of nonunary vertices inject into the L+B nonunary vertices.

For an ordinary prime b and M=2^h 5^t>=2, q_0=b and q_(j+1)=M q_j-1, the affine map modulo b is a permutation (gcd(M,b)=1). Its orbit of 0 returns in at most b positive steps by pigeonhole and invertibility. The corresponding q_j is a proper multiple of b, since the path strictly increases. Thus at most b-1 prime edges are possible, and the endpoint is <=b M^(b-1). The exact period is b if M=1 modulo b, otherwise ord_b(M); use (M-1)q_j-1=M^j((M-1)b-1).

For H>=2, if (H,U] contains no variation-critical vertex, every p in the cutoff prefix descends to a variation-critical vertex b<=H. Any nonempty connecting path consists of equal-M unary vertices, including b, so M=M(b)<=(b+1) and the whole prefix lies <=Cstar(H)=H(H+1)^H.

Assume L<=L0, J<=J0, L0>=1. Define H_0=2, H_(i+1)=(16L0+9)Cstar(H_i)^(2L0), N=4L0+J0+1. Then
**max(a,e)<ceil(log2 H_N).**
Otherwise each interval (H_i,H_(i+1)] must contain a variation-critical vertex: if not, the reduced root product R of its upper prefix satisfies R<=Cstar(H_i)^L0. Existing positive rational gap >=1/(4R^2) to either source target t(2^a), t(5^e), t(z)=2z/(z+1). Choose the target whose other exponent is >=ceil(log2 U), U=H_(i+1). Its gap is <=4L0/U+2/U <1/(4 Cstar(H_i)^(2L0)), by the checked leaf-bound tail and source error. Contradiction. N disjoint intervals contradict C<=4L+J. If both sources nonempty, r>=2 allows N=4L0+J0-3. This is a conditional explicit bound, not H2. No giant tower evaluated. On bounded-L classes, bounded J iff bounded K, but J counts changes rather than non-2 vertices and imposes no cap on multiplier magnitudes. Unbounded exponent sequences with bounded L must have J->infinity.

## Count-free resolution

For any fixed actual cutoff prefix S, if no variation-critical vertex intervenes, new vertices can only extend old unary roots b using constant M(b); nonunary roots cannot extend. Enumerate all lengths j_b until a certified composite, excluded 5, or missing vertex <=H. Finite termination follows above. The relaxed enlarged prefix ratio is
F=2^(u+sum j_b h_b) 5^(v+sum j_b t_b)/prod q_(j_b).
Discard F>=2. For F<2 the strict positive gap to t(z) occurs iff z>F/(2-F); its least possible value for z an eligible power of 2 or 5 is attained at the first such power, by monotonicity. The exponent lower bounds include the exact prefix weight and the original H2 e>=41 where relevant. Let delta be the minimum over both targets and finite retained choices. K25's uniform tail and the source error give a variation-critical vertex in (H,2^m] whenever 2^m>H, [4(m+1)^2+10]/2^m<delta and max(a,e)>=m. No total L,J bound is assumed for this resolution. Hence any diagonal prime-membership limit of an escaping sequence has infinitely many variation-critical vertices in the limit itself; if the limit has finitely many leaves, it has finitely many branches and unary parents of nonunary vertices, so infinitely many actual changes remain.

## Flexible odd-exponent representatives

Choose one positive odd exponent h1=1 mod4 and one h3=3 mod4, separately for each solution if desired, with no magnitude cap. A unary vertex is bad if t>0, or if h is odd and differs from the chosen representative of its class. All even h allowed. Let D=count of bad unary vertices. In a contiguous good unary block, all vertices >5 and residues modulo 5 belong to {1,2,3}. For q=2^h p-1, odd h forces p=q=1 mod3; even h forces p=2,q=1 mod3. Thus an even-h edge occurs at most once, first. For odd h the mod5 transitions are 1 --class1-->1; 1 --class3-->2; 2 --class1-->3; 3 --class3-->3, all others forbidden. Odd labels have at most 3 changes, since actual representatives are fixed within the block. A possible first even edge and initial vertex label add at most one each. Thus <=5 changes per good block. Maximal unary chains number <=L+B, since their bottom vertices inject into nonunary children. Removing D bad vertices gives <=L+B+D good blocks, with <=2D edges touching bad vertices. Consequently
**J<=5(L+B+D)+2D<=10L+7D.**
Bounded L,D imply bounded exponents independent of representative values. In particular all even powers and h=1,3 allowed; a weaker corollary allows M in {2,4,8,16}. If e fixed, mixed vertices are bounded by e. Even choosing optimal odd representatives separately in every solution cannot keep D bounded in an escaping bounded-L sequence. Reuses prior mod4 stabilization observation; no claim of historical priority.

## Executed results and scope

Python standard library exact calculations, 2,490 affine period checks, 9,590 ordinary prime starts <=100000 for complete small-multiplier path enumeration (2,4,8,16), 6,230 edge occurrences, max 7 edges, max endpoint 697212343; independent trial-division implementation agrees. 11 prefixes of genuine a=18,e=4 control (outside H2 cutoff). Conditional base prefix of 68 primes and 69 one-prime extensions from previous research, not exhaustive H2 search: base K=23,J=15; across extensions K=23..24,J=15..16; 71 relaxed choices all retained, 67 branches without constant-M extension, 2 with potential one-edge extension, resolution m=40..43. No branch elimination. Two generator runs byte-identical. Independent result: INDEPENDENT_VARIATION_CERTIFICATES_ACCEPTED 9590 69 11. All small-multiplier primes by trial division; for large conditional rays only proper divisor/Fermat failure/exclusion/missing-prefix stops are used; passing sieve not certified prime.

Full reproducibility package is the locally generated multiplier_variation_20261130.zip attached to the research conversation. Exact SHA256:
variation.py d6fc5d85e12d9f73cbdfb2f212d4e85cb1c6dd8732a845aead0bead4f8036fbb
independent.py b357a5b4f30eca810ed35131cf6eed52b032429d0cd9a4b18f55ae43ab9ef822
conditional_inputs.json 994eeedfb04ff8b818fd0a1ae5c69a16b3688c3d7355548ec942a8d8ffb363be
result.json e244a127b3d8e6c5e905d5284f4b588909257eed751f898105a65f8e5e64acf3
Erdos1052MultiplierVariation.lean 2dea19568b0408777054e75febccaa86b410dc35f9053f940f550da3cb603862
Commands: python variation.py conditional_inputs.json > result.json; python independent.py result.json conditional_inputs.json.
Lean arithmetic candidates (8) are unverified because Lean/lake/Mathlib unavailable here. Entire forest lifting is a paper proof. No new checked declarations counted. Original H2, uniform L bound, bounded L implies bounded J or D, general L5>=3 remain open. No official submission/lease/assignment change.
