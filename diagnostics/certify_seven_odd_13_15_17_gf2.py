#!/usr/bin/env python3
"""Exact independent integer-bit GF(2) checks for 7x13, 7x15, 7x17 and Border(7,15,2,45,7).
No random search, floating point, or precomputed rank is used by this verifier.
This is not a Lean kernel proof.
"""
F13 = (
    (13, 5370, 263),
    (25, 7945, 7372),
    (60, 88, 2217),
    (17, 2556, 1604),
    (78, 3478, 2118),
    (115, 4234, 6017),
    (110, 4701, 6108),
    (11, 4754, 3444),
    (28, 539, 6546),
    (103, 1139, 927),
    (75, 1789, 1077),
    (116, 4557, 7270),
    (26, 6921, 6736),
    (105, 5978, 2088),
    (76, 864, 2995),
    (6, 1589, 2637),
    (98, 5962, 3873),
    (61, 877, 5652),
    (74, 6556, 1226),
    (123, 2415, 1211),
    (86, 7127, 3309),
    (99, 8161, 4670),
    (108, 277, 3069),
    (34, 492, 5553),
    (55, 406, 6903),
    (73, 1654, 8008),
    (65, 5592, 5669),
    (32, 6735, 7163),
    (4, 2676, 3868),
    (41, 2910, 5244),
    (109, 3489, 4460),
    (53, 803, 7340),
    (69, 7123, 739),
    (71, 3475, 694),
    (62, 5765, 7592),
    (87, 2844, 4995),
    (101, 7855, 5148),
    (104, 7328, 2861),
    (70, 751, 5618),
)
F15 = (
    (5, 8864, 10654),
    (42, 8466, 17762),
    (23, 1645, 26599),
    (76, 16352, 4787),
    (96, 5362, 22973),
    (7, 22620, 20184),
    (51, 5092, 336),
    (15, 17656, 3623),
    (78, 26583, 4774),
    (127, 5845, 29988),
    (66, 29091, 16510),
    (86, 28521, 6698),
    (34, 26040, 31967),
    (29, 9598, 26062),
    (21, 9707, 17130),
    (120, 10080, 1919),
    (65, 9917, 6275),
    (123, 32141, 17392),
    (79, 28560, 22801),
    (8, 4396, 14144),
    (1, 22867, 7669),
    (33, 21722, 26085),
    (52, 17198, 1571),
    (61, 13673, 20496),
    (72, 13596, 15100),
    (16, 2437, 25945),
    (98, 23752, 5090),
    (2, 4404, 30612),
    (11, 2812, 24083),
    (58, 19864, 28608),
    (18, 21693, 4271),
    (45, 15032, 6622),
    (43, 20168, 19319),
    (91, 5208, 4591),
    (28, 19134, 5056),
    (125, 14118, 13094),
    (118, 5588, 27593),
    (94, 11580, 29577),
    (101, 3325, 29298),
    (81, 25144, 24362),
    (35, 7720, 11938),
    (47, 10674, 19599),
    (40, 27855, 1215),
    (88, 17666, 15422),
    (31, 19793, 24106),
)
E17 = (
    (55, 129081, 75393),
    (111, 44018, 7358),
    (54, 76722, 31549),
    (32, 83755, 119222),
    (30, 14371, 2691),
    (82, 97742, 52883),
    (116, 107529, 89154),
)
F17 = tuple((x,y << 2,z << 2) for x,y,z in F15) + E17

def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()-1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)

def full_rows(m, factors):
    assert all(0 < x < 128 and 0 < y < 2**m and 0 < z < 2**m for x,y,z in factors)
    rows=[]
    for i in range(7):
        for j in range(m):
            for k in range(m):
                w=0
                for t,(x,y,z) in enumerate(factors):
                    s=t*(7+2*m)
                    xi=(x>>i)&1
                    yj=(y>>j)&1
                    zk=(z>>k)&1
                    if yj and zk: w |= 1 << (s+i)
                    if xi and zk: w |= 1 << (s+7+j)
                    if xi and yj: w |= 1 << (s+7+m+k)
                rows.append(w)
    return rows

def border_rows(d, old, extra):
    m=d+2
    rows=[]
    for i in range(7):
        for j in range(m):
            for k in range(m):
                if j>=2 and k>=2:
                    continue
                w=0
                for t,(x,y,z) in enumerate(extra):
                    s=t*(7+2*m)
                    xi=(x>>i)&1
                    yj=(y>>j)&1
                    zk=(z>>k)&1
                    if yj and zk: w |= 1 << (s+i)
                    if xi and zk: w |= 1 << (s+7+j)
                    if xi and yj: w |= 1 << (s+7+m+k)
                for t,(x,y,z) in enumerate(old):
                    s=len(extra)*(7+2*m)+4*t
                    xi=(x>>i)&1
                    if j<2 and k>=2 and xi and (z>>(k-2))&1:
                        w |= 1 << (s+j)
                    if j>=2 and k<2 and xi and (y>>(j-2))&1:
                        w |= 1 << (s+2+k)
                rows.append(w)
    return rows

def critical(m):
    return (7*m*m+2*m+4)//(2*m+5)

def main():
    for m,f in [(13,F13),(15,F15),(17,F17)]:
        assert len(f)==critical(m)
        rows=full_rows(m,f)
        q=rank(rows)
        assert q==7*m*m==len(rows), (m,q)
        print(f"FULL_TANGENT_GF2_VERIFIED m={m} terms={len(f)} rows={len(rows)} cols={len(f)*(7+2*m)} rank={q}")
    rows=border_rows(15,F15,E17)
    q=rank(rows)
    assert len(rows)==448 and q==448, q
    print(f"BORDER_GF2_VERIFIED d=15 h=2 base=45 extra=7 rows=448 cols={7*41+45*4} rank={q}")
    print("LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED")

if __name__=="__main__":
    main()
