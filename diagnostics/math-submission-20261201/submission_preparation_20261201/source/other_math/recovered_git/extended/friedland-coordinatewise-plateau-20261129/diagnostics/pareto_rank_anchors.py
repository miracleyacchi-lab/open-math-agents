#!/usr/bin/env python3
"""Exact 3-dimensional Pareto frontier of Friedland rank-plateau formats.

For each fixed dimension-count rank r, a solved A×B×C tangent certificate
implies all smaller (a,b,c) with a≤A, b≤B, c≤C and the same r by exact
coordinate truncation. This script computes the coordinatewise-maximal
formats for finite parameter boxes; it does not assert those anchors
are proved. The defective (3,odd,odd) exceptions are excluded.
"""
from __future__ import annotations
from collections import defaultdict

def rank(a:int,b:int,c:int)->int:
    den=a+b+c-2
    return (a*b*c+den-1)//den

def admissible(a:int,b:int,c:int)->bool:
    return (3<=a<=b<=c<=(a-1)*(b-1)
            and not (a==3 and b==c and b%2==1))

def dominates(big:tuple[int,int,int],small:tuple[int,int,int])->bool:
    return all(x>=y for x,y in zip(big,small))

def pareto_anchors(a_max:int,b_max:int):
    if a_max<3 or b_max<a_max:
        raise ValueError("require 3 <= a_max <= b_max")
    groups=defaultdict(list)
    count=0
    for a in range(3,a_max+1):
        for b in range(a,b_max+1):
            for c in range(b,(a-1)*(b-1)+1):
                if admissible(a,b,c):
                    groups[rank(a,b,c)].append((a,b,c))
                    count+=1
    fronts={}
    for r,points in groups.items():
        maximal=[]
        for xyz in sorted(points,reverse=True):
            if not any(dominates(big,xyz) for big in maximal):
                maximal.append(xyz)
        fronts[r]=maximal
    return count,groups,fronts

def check(a_max:int,b_max:int):
    total,groups,fronts=pareto_anchors(a_max,b_max)
    anchors=sum(len(v) for v in fronts.values())
    for r,items in groups.items():
        for small in items:
            assert any(dominates(big,small) for big in fronts[r])
            for big in fronts[r]:
                assert rank(*big)==r
        for i,first in enumerate(fronts[r]):
            for second in fronts[r][i+1:]:
                assert not dominates(first,second)
                assert not dominates(second,first)
    print(f"FRIEDLAND_3D_PLATEAU_FRONTIER a<= {a_max} b<= {b_max}: "
          f"total={total}, anchors={anchors}, "
          f"reduction={100*(total-anchors)/total:.2f}%, "
          f"rank_classes={len(fronts)}",flush=True)
    return total,fronts

if __name__=="__main__":
    for a,b in [(5,12),(5,25),(7,14),(8,17),(10,16)]:
        check(a,b)
    print("ALL_FINITE_PARETO_DOMINANCE_CHECKS_PASSED")
    print("MATHEMATICAL_LEMMA_KERNEL_ACCEPTANCE_PENDING")
