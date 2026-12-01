# Why the three-axis-3 two-dimensional block construction cannot simply be reused for a=4

For a=4, m=2s with s>=2, the proposed rank is

    r=ceil(4m^2/(4+2m-2))=ceil(2m^2/(m+1))=2m-1=4s-1.

Suppose each of the r rank-one points has its second and third factors both supported in the **same** one of s distinct 2-dimensional coordinate blocks W_b, Z_b, with r_b points assigned to b and sum_b r_b=r. The first-axis factors may be arbitrary in C^4.

For every ordered offdiagonal output block V ⊗ W_b ⊗ Z_c (b != c), the dimension is 4*2*2=16. The only tangent variables contributing are (i) the 2 third-factor coordinates Z_c at each of the r_b points assigned to b, yielding at most 2r_b columns; and (ii) the 2 second-factor coordinates W_b at each of the r_c points assigned to c, yielding at most 2r_c columns. Consequently surjectivity requires

    2(r_b+r_c) >=16  =>  r_b+r_c>=8   for all b!=c.

Sum over the s(s-1)/2 unordered pairs: (s-1)*sum_b r_b >= 8*s(s-1)/2. Since s>=2, this implies

    r=sum_b r_b>=4s,

contradicting the expected r=4s-1. Therefore **no** block-aligned diagonal rank-one construction of this type can prove the a=4, even m>=4 family with the optimal term count. This does not imply the 4xm xm conjecture is false: direct exact GF101 tangent certificates were found for m=4,5,6,8 with non-block-aligned points.

This restriction is a new elementary structural no-go for a particular construction, not a theorem about arbitrary tensor ranks or all first axes. It explains why the proof technique that settles all a=3 even widths does not extend mechanically to a=4.