#!/usr/bin/env python3
"""Invert Friedland critical rank staircases in exact integer arithmetic.

Instead of looping through every third-axis width c, compute the exact
integer interval on which the predicted rank is B+1-k directly.
No numerical approximation, random seed or floating point operations.

Proof:
 B=(a-1)(b-1), s=a+b-2, D=c+s, d=B-c.
 abc=(B+1)D - s(d+1).
 Therefore ceil(abc/D)=B+1-floor(s(d+1)/D).
 The inequality k <= s(d+1)/D < k+1 is equivalent to
    s(B-k)/(s+k+1) < c <= s(B+1-k)/(s+k).
"""
from __future__ import annotations

def predicted_rank(a:int,b:int,c:int)->int:
    q=a+b+c-2
    return (a*b*c+q-1)//q

def deficit(a:int,b:int,c:int)->int:
    assert 3<=a<=b<=c<=(a-1)*(b-1)
    B=(a-1)*(b-1)
    s=a+b-2
    return ((B+1-c)*s)//(c+s)

def plateau(a:int,b:int,k:int)->tuple[int,int] | None:
    assert 3<=a<=b and 0<=k<=(a-1)*(b-1)
    B=(a-1)*(b-1)
    s=a+b-2
    lo=max(b,s*(B-k)//(s+k+1)+1)
    hi=min(B,s*(B+1-k)//(s+k))
    return (lo,hi) if lo<=hi else None

def all_anchors(a:int,b:int):
    assert 3<=a<=b and b<=(a-1)*(b-1)
    B=(a-1)*(b-1)
    kmax=deficit(a,b,b)
    for k in range(kmax,-1,-1):
        interval=plateau(a,b,k)
        if interval is not None:
            yield {"a":a,"b":b,"k":k,
                   "cmin":interval[0],"cmax":interval[1],
                   "rank":B+1-k}

def audit():
    blocks_tested=0
    widths_tested=0
    for a in range(3,31):
        for b in range(a,81):
            B=(a-1)*(b-1)
            by_rank={}
            for c in range(b,B+1):
                r=predicted_rank(a,b,c)
                k=deficit(a,b,c)
                assert r==B+1-k
                by_rank.setdefault(k,[]).append(c)
                widths_tested+=1
            anchors=list(all_anchors(a,b))
            assert len(anchors)==len(by_rank)
            for entry in anchors:
                k=entry["k"]
                x=by_rank[k]
                assert x==list(range(entry["cmin"],entry["cmax"]+1))
                assert entry["rank"]==predicted_rank(a,b,entry["cmax"])
                assert all(predicted_rank(a,b,c)==entry["rank"]
                           for c in x)
                blocks_tested+=1
    print("CRITICAL_RANK_CLOSED_FORM_EXHAUSTIVE_INTEGER_AUDIT",
          f"widths={widths_tested} plateaus={blocks_tested}",flush=True)
    for a,b in [(5,5),(5,6),(7,9),(20,20)]:
        anchors=list(all_anchors(a,b))
        print(f"ANCHOR_SUMMARY a={a} b={b} critical_widths="
              f"{(a-1)*(b-1)-b+1} anchor_count={len(anchors)}")
        if (a,b)==(5,5):
            print("FIVE_BY_FIVE",anchors)

if __name__=="__main__":
    audit()
