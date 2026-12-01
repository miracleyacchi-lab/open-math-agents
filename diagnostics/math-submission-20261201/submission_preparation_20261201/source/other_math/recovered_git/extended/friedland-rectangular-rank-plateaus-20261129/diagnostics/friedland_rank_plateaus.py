#!/usr/bin/env python3
"""Locate the exact dimension-count rank plateaus in the critical range.

The theorem that a full tangent at c+1 descends to c when the expected
ranks agree is proved algebraically in TangentTruncationPlateau.lean
(kernel acceptance of this NEW file remains to be checked).

A plateau [L,R] needs only a spanning certificate at R. Jump endpoints
remain genuinely separate proof obligations unless a DIFFERENT
inductive theorem applies. This arithmetic planning script never
claims a theorem for all (a,b) from one finite table.
"""
from __future__ import annotations
import argparse

def critical_rank(a: int, b: int, c: int) -> int:
    assert 3 <= a <= b <= c <= (a-1)*(b-1)
    denominator=a+b+c-2
    return (a*b*c+denominator-1)//denominator

def critical_rank_staircase(a: int, b: int, c: int) -> int:
    """Equivalent exact floor formula by distance from the critical edge.

    Let B=(a-1)(b-1), d=B-c, s=a+b-2, D=c+s. Then
      ab*c = (B+1)*D - s*(d+1).
    Hence ceil(ab*c/D) = B+1-floor(s*(d+1)/D).
    """
    if not 3 <= a <= b <= c <= (a-1)*(b-1):
        raise ValueError("outside critical range")
    B=(a-1)*(b-1)
    d=B-c
    s=a+b-2
    D=c+s
    return B+1 - ((d+1)*s)//D


def plateaus(a: int, b: int) -> list[tuple[int,int,int]]:
    if not 3 <= a <= b:
        raise ValueError("require 3 <= a <= b")
    limit=(a-1)*(b-1)
    if b>limit:
        return []
    groups=[]
    start=b
    previous=critical_rank(a,b,b)
    for c in range(b+1,limit+1):
        value=critical_rank(a,b,c)
        if value!=previous:
            groups.append((previous,start,c-1))
            start=c
            previous=value
    groups.append((previous,start,limit))
    return groups

def main() -> None:
    parser=argparse.ArgumentParser()
    parser.add_argument("--a",type=int,default=7)
    parser.add_argument("--b",type=int,default=9)
    args=parser.parse_args()
    p=plateaus(args.a,args.b)
    count=sum(end-start+1 for _,start,end in p)
    assert count==(args.a-1)*(args.b-1)-args.b+1
    assert all(all(critical_rank(args.a,args.b,c)==r
                   and critical_rank_staircase(args.a,args.b,c)==r
                   for c in range(start,end+1))
               for r,start,end in p)
    for r,start,end in p:
        print(f"r={r:3}   c in [{start:3},{end:3}]"
              f"   verify tangent only at c={end}")
    print(f"EXACT_PLATEAU_PARTITION a={args.a} b={args.b} "
          f"formats={count} rank_blocks={len(p)} "
          f"shorter_formats_from_projection={count-len(p)}")
if __name__=="__main__":
    main()
