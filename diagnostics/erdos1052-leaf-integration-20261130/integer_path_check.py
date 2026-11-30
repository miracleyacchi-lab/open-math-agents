#!/usr/bin/env python3
"""Audit a composite-allowed integer path, not an ExactBalance solution."""
from math import gcd
from pathlib import Path
import json


def v2(n):
    answer = 0
    while n%2 == 0:
        n //= 2
        answer += 1
    return answer


def main():
    controls = []
    for k in range(4,401,4):
        a = 3*k
        x = 2**k
        z = x*x-x
        nodes = [z//2**j+1 for j in range(k)]
        assert nodes[0] == x*x-x+1
        assert nodes[-1] == 2**(k+1)-1
        assert 2**a+1 == (x+1)*nodes[0]
        assert gcd(x+1,nodes[0]) == 1
        assert all(p%2 == 1 and p%5 == 1 for p in nodes)
        assert all(p+1 == 2*q for p,q in zip(nodes,nodes[1:]))
        charges = [v2(p+1) for p in nodes]
        assert charges == [1]*(k-1)+[k+1]
        assert sum(charges) == 2*k
        assert 2*max(charges) <= a < 2*sum(charges)
        controls.append({"k":k,"a":a,"maximum_charge":max(charges),
                         "cumulative_charge":sum(charges)})
    assert [(2**4*(2**4-1))//2**j+1 for j in range(4)] == [241,121,61,31]
    assert 121 == 11**2
    assert 2**12+1 == 17*241 and 17+1 == 2*3**2
    result = {
        "ok":True,
        "scope":"Composite-allowed integer identities only; unexpanded partner packet retained",
        "controls":controls,
        "first_path":[241,121,61,31],
        "first_source_packets":[17,241],
        "first_path_composite_vertex":121,
        "prime_path_claimed":False,
        "source_complete_prime_forest_claimed":False,
        "total_forest_leaf_count_claimed":False,
        "counterexample_to_exact_balance_compression_claimed":False,
    }
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"ok":True,"integer_path_controls":len(controls),
                      "first_path":[241,121,61,31],
                      "source_complete_prime_forest_claimed":False},indent=2))


if __name__ == "__main__":
    main()
