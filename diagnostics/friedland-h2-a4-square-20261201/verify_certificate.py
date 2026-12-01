#!/usr/bin/env python3
"""Standard-library check for the published base and width-4 certificates."""
from pathlib import Path
import json

P = 101

def tangent(X, Y, Z):
    m = len(Y[0])
    out = []
    for i in range(4):
        for j in range(m):
            for k in range(m):
                row = []
                for t in range(len(X)):
                    row += [Y[t][j]*Z[t][k] % P if a == i else 0 for a in range(4)]
                    row += [X[t][i]*Z[t][k] % P if a == j else 0 for a in range(m)]
                    row += [X[t][i]*Y[t][j] % P if a == k else 0 for a in range(m)]
                out.append(row)
    return out

def rank(A):
    a = [[v % P for v in row] for row in A]
    n = len(a)
    d = len(a[0])
    r = 0
    for j in range(d):
        if r == n:
            break
        k = next((k for k in range(r, n) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, P)
        for h in range(r+1, n):
            mul = a[h][j] * inv % P
            if mul:
                for l in range(j+1, d):
                    a[h][l] = (a[h][l] - mul*a[r][l]) % P
                a[h][j] = 0
        r += 1
    return r

def det(A):
    a = [row[:] for row in A]
    n = len(a)
    d = 1
    for i in range(n):
        k = next((j for j in range(i, n) if a[j][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            d = -d
        q = a[i][i]
        d = d*q % P
        inv = pow(q, -1, P)
        for j in range(i+1, n):
            mul = a[j][i]*inv % P
            if mul:
                for l in range(i+1, n):
                    a[j][l] = (a[j][l]-mul*a[i][l]) % P
                a[j][i] = 0
    return d % P

def verify(data):
    b, s = data["base"], data["step_test"]
    X, Y, Z = b["X"], b["Y"], b["Z"]
    M = tangent(X, Y, Z)
    cols = b["selected_columns"]
    assert len(cols) == len(set(cols)) == 36
    assert det([[row[j] for j in cols] for row in M]) == b["det_mod101"] == 24
    assert rank(M) == 36
    for V, normal in [(Y, s["normalY"]), (Z, s["normalZ"])]:
        assert rank(normal) == 2
        for t in range(5):
            assert sum(X[t][2+a]*normal[a][j]*V[t][j]
                       for a in range(2) for j in range(3)) % P == 0
    nz, ny = s["normalZ"], s["normalY"]
    assert (nz[0][0]*ny[1][0]-nz[1][0]*ny[0][0]) % P == s["coupling_det_mod101"] == 20
    X1 = X + [point["x"] for point in s["new_points"]]
    Y1 = [row + [0] for row in Y] + [point["y"] for point in s["new_points"]]
    Z1 = [row + [0] for row in Z] + [point["z"] for point in s["new_points"]]
    assert rank(tangent(X1, Y1, Z1)) == s["new_rank"] == 64
    print("FRIEDLAND_A4_GITHUB_CERTIFICATE_ACCEPTED")

if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("CERTIFICATE.json").read_text()))
