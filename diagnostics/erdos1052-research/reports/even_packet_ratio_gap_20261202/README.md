# Erdős 1052 — even-e packet budget >=7 and collective positive-packet gap (2026-12-02)

M=paper proof, C=executed exact arithmetic, P=uncompiled candidate, O=open. Original H2 unchanged. Start index 339bcc4fb2f46197e4c9f4d48ddea502b1286302, ledger 8a2c6f982eb402586fa21aef3e7227034cbfb007, prior even_packet_digits README 200b8870f963ce0355adafe20e8f6ac459cdca41. Integrated 2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623, verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b retrieved. Parent PR42923 merged; R2 PR169273 open/unmerged, head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95, one file. No previous K/C added.

## M: normalization

Assume positive exact balance (E), unique ordinary supply and complete disjoint two-source forests; ordinary primes exclude 2,5. X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h=floor(log2(5^X))<=a. Write even e=b*u, b=2 or4 (8 does not divide e), u odd. For d>1,d|u, Q=Phi_(2bd)(5) is an odd 5-free squarefree packet >1, with complete ordinary descendant forest S. For H=sum_S v2(p+1), T=sum_S v5(p+1), cancellation gives F=prod_S(1+1/p)=2^H*5^T/Q. The base supplies {13,7} for b=2 (h0=4,F0=16/13) or {313,157,79} for b=4 (h0=6,F0=320/313). All packets disjoint and F(D5)=2^(Y+1)/(5^X(1+5^-e))<2, so 1<F<2/F0.

Put c=d/rad(d), x=5^(bc), eps=mu(rad(d)), D=b*phi(d), R=Q/5^D. The Mobius product R=prod_(j|rad(d))(1+x^-j)^mu(rad(d)/j) has first factor (1+1/x)^eps. Other odd j>=3 have total increments <=S0=1/[x(x^2-1)]<1/x^2. The remaining product is between 1-S0 and 1/(1-S0) by expansion/geometric bound. Hence

 (1+1/x)^eps*(1-S0)<=R<=(1+1/x)^eps/(1-S0),
 1-1/x<R<x/(x-1).

Writing z=T-D gives 1<F=2^H*5^z/R<2/F0, with strict endpoints (2^H*5^z)(1-1/x)<F<(2^H*5^z)/(1-1/x). Uniform x>=25 or625.

## M: every nonbase H>=7, H=8,9,11,13 impossible

By monotonicity in integer z, H=1,2,4,6,8,9,11,13 have no admissible shift. H=3,5,7,10,12 allow only z=-1,-2,-3,-4,-5 respectively. For H=1,2 low shift z<=-1; H=3,4 low<=-2; H=5,6 low<=-3; H=7,8,9 low<=-4; H=10,11 low<=-5; H=12,13 low<=-6. High shifts start one above the low bound except H=3,5,7,10,12, where exactly one intermediate shift remains. Exact lower/upper rational bounds at x=5^b establish all 26 endpoint rows (see ratio_audit.py).

H=3 requires F>(8/5)(24/25)=192/125. If 3 occurs it consumes h=2, leaving at most one p>=7, so F<=32/21<192/125. Otherwise at most three p>=7, F<=(8/7)^3<192/125. H=3 impossible.

H=5 requires F=(32/25)/R<4/3, so 3 absent; closure excludes 11 and17. If 7 absent, 13 also absent, and at most five distinct p>=19; F<=prod_{p=19,23,29,31,37}(1+1/p)=921600/765049<(32/25)(24/25), contradiction. For b=2 base already contains7. For b=4 and 7 present, x>=625 gives F>(32/25)(624/625). If 13 absent, budget h(7)=3 leaves at most two further p>=19,23; F<=3840/3059 below this lower bound. If 13 present, h(13)=1, leaving exactly one h=1 p>=29 (19 and23 have h>=2, 3,5,7,11,13,17 excluded or used). F<=(16/13)(30/29)=480/377 again below lower bound. H=5 impossible.

Thus H>=7 for every nonbase d with no exponent cutoff, and H=8,9,11,13 impossible. H<=4 recovers prior result, not new.

## M: simultaneous strengthening for b=2

For squarefree d>1, mu(d)=+1, b=2, x=25; R>=(26/25)(1-1/15600)>128/125. Thus H=7 (z=-3) impossible. H=10,12 or >=14. For H10, F>A=(1024/625)(24/25); for H12, F>B=(4096/3125)(24/25). The collective product is <13/8; A^2>13/8, A*B>13/8, B^3>13/8. At most one H10, incompatible with H12; otherwise at most two H12. For r>=1 positive-sign squarefree packets their aggregate H>=14r-4 (r=0 gives zero). For w=omega(u)>=1, r=2^(w-1)-1, disjointness yields

 Y>=h0+7*(tau(u)-1) (both b),
 Y>=4+7*(tau(u)-1)+max(0,7*r-4) (b=2).

Hence tau(u)<=1+floor((Y-h0)/7), Omega(u)<=floor((Y-h0)/7). w>=3 requires Y>=70,X>=31 for b2, Y>=55,X>=24 for b4. w>=4 requires Y>=154,X>=67 or Y>=111,X>=48 respectively. No unconditional X exclusion or absolute upper bound. Even e only.

## C/P/O

Local ratio_audit.py executed and replayed, exact 26 endpoint rows, 4976 envelope regressions, aggregate count and threshold controls. Supplementary independent squarefree residue audits: child-before-parent labeled forests vs canonical unlabeled weighted-tree multiset DP, cap t at K=b+2 retaining parity, use mod 3*5^K, only reject exact small composites/duplicates/invalid labels and necessary root order, unknown values not declared prime. All H5 residues empty; H6 relaxed 3/5 canonical survivors for b2/b4, all positive contain19. All H6 excluded by ratio proof (not by congruence audit). 4 rows, identical canonical survivor sets; finite controls are not substitutes for universal proof. RUN.sh -> ALL_EVEN_PACKET_RATIO_CERTIFICATES_REPRODUCED. Lean/lake unavailable; three arithmetic candidates uncompiled, no axiom audit, no new K. Original H2 and R2 children O, no official submission/assignment/lease/beat/note changes.

Full local archive includes README (SHA256 b33be04af03fe36872e354baa6284de609a2f51e7cc6ca0354063d78cf6d885c), audit.py 434a0fb6b27d0072f52c439ddc41d6fc6b4509eb11ae89c09c059e50fa42026a, verify.py 5d764aa6a5963005b6b267d39e94b6ae585caa1f4595e4104785b2b73630580e, ratio_audit.py b09d476ea688a32073d463c64c37202a1e4461a33780477b0be1dad93641230b, result.json fea9334e71f0611901e5c59dd396147aa911f401683c3bd358f4807d2f18da36, verification.json cac206a6a766c68f6a390547b9eb976039e3361eef3f10b99ac19fad8ca1e6f0, ratio_verification.json 6b311132efbff3c99175f5d9af3401f5665c31a8e70c6d1f01b7b9e04a5c0604, PacketRatio.lean and RUN.sh. Reproduce python ratio_audit.py; local audit and verify separately. This public summary is not byte-identical to local README. Next: connect collective packet restrictions to unbounded total transfer or one large prime factor, not merely more finite exclusions.
