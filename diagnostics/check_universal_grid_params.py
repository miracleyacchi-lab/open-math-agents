#!/usr/bin/env python3
"""Exact parameter-count audit for the perfect-grid square format for every a.

The mathematical proof is elementary polynomial algebra and parity;
the finite loop is a regression check, NOT an induction proof.
Every constructed candidate has a*d*d tensor entries and
(a*d*d)+2 local derivative columns; global r0=g² for m=d*g.
"""
from __future__ import annotations

def grid(a:int)->tuple[int,int]:
    assert a>=5
    if a%2:
        d=a-2
        g=((a-1)**2-2)//2
        assert (a-1)**2%2==0
    else:
        d=(a-2)//2
        g=d*d+d-1
    return d,g

def audit():
    assert {a:grid(a) for a in (5,6,7,8,10,12)}=={
        5:(3,7),6:(2,5),7:(5,17),8:(3,11),10:(4,19),12:(5,29)}
    for a in range(5,10001):
        d,g=grid(a)
        assert 2<=d and 1<=g
        assert a+2*d*g-2==a*d*d
        m=d*g
        assert m>=a
        num=a*m*m
        den=a+2*m-2
        assert den==a*d*d
        assert (num+den-1)//den==g*g
        assert 2*d*g+a == a*d*d+2
    print('GRID_UNIVERSAL_FIRST_AXIS_ARITHMETIC_CHECKED a=5..10000')
    print('UNIFORM_LOCAL_TANGENT_SURJECTIVITY_STILL_UNPROVED')

if __name__=='__main__':audit()
