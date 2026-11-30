# Two-step smooth-multiplier chain bound — 2026-11-30

Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, unchanged. Conditional on the earlier 68-prime subset S of the ordinary support, odd e >= 41 and a = 2 mod 4. H2 is NOT proved.

Parent PR #42923 is merged; main parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 matches. The public PR discussion returned no comments. FiveSupport.simple_prime and no_bad_simple_odd imply unique suppliers and all ordinary primes other than 3 equal 1 mod 3. The prime 3 is supplied by 5^e+1. The unowned subset F of S has size 26, min(F)=1249; all outside primes exceed L=227903678 by abundance.

For any outside p, a parent s with p | s+1 has s=cp-1 with even c. If c<2498, there cannot be any other ordinary prime factor of s+1: an already owned prime is impossible and every available ordinary prime is >=1249. Nor can p occur twice. Thus c=2^u*5^v with u>=1; s,p=1 mod 3 imply u+v odd. The finite list c<2498 is sifted by exact small-prime divisibility. Retaining a composite merely weakens the bound. If none remains, c>=2498. This holds for arbitrarily large p.

For any ascending chain beginning at t, telescoping with next >= 2t-1 bounds abundance by (t+1)/(t-1). For a first vertex p with next multiplier >=c, the bound is ((p+1)/p)*cp/(cp-2). The second factor decreases in c. Maximize over retained first multipliers and fallback c>=2498, bounding the subsequent chain at each retained s=cp-1 using its own minimum multiplier. Since 2*1249*(L+1)>500000000001, the finite first-parent window extends to 500 billion. Above it each attached chain is bounded by (M+2)/M. The disjoint packing maximizes gains over singleton baselines. For chains starting at smooth-minus-one leaves, within u<=96,v<=48 round increments upward to denominator 10^40; outside the rectangle the increment is <=3/(2^u*5^v), giving the geometric complement 3*(5/(4*2^96)+1/(4*5^48)). Their product is bounded by 1/(1-T) for sum T<1. All unbounded sizes are covered.

Results: 340 prime rows, 1229 small sieve primes. The new cutoff for least outside prime is 3900969649; the exact upper there is below 2 by about 1.7756944e-10. Five of the previous 77 branches are excluded by exact rational comparison: 3898628599, 3981408127, 3985999999, 3999804799, 3999996799. 72 remain. This does not prove that S is mandatory, eliminate S entirely, or bound a.

Reproduce from repository root:
python diagnostics/erdos1052_disjoint_frontier_20261130.py > prior_result.json
python diagnostics/erdos1052_owner_chain_20261130.py prior_result.json > owner_chain_result.json

Two local runs of the new program agreed byte-for-byte. All final 77 comparisons were rechecked using Fraction; this is not a fully independent search reconstruction. No Lean executable was available in the local calculation environment. The two proposed arithmetic lemmas are untested and not claimed kernel accepted. No official Left to Solve API action was taken.

Code commit: 43f9df969adb01808235fb7aa75fd6eb2044852b.
Lean candidate: 8eec4d89ba7d66e4673d5984162cf3f9deb85db5.
