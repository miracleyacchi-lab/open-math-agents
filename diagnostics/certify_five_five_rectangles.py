#!/usr/bin/env python3
"""Full exact GF(3) right-inverse audit for eight 5x5xc rank plateau anchors.

The 108 factor triples below are FIXED integers encoding vectors in base 3,
not random inputs. Each Jacobian is rebuilt from the three tensor-factor
formulas, then an independent packed GF(3) Gauss-Jordan algorithm constructs
a right inverse and proves every original row of A*B=I. This script uses
only Python's standard library. Lean kernel checking is separate.
"""
from __future__ import annotations

FACTORS = {5:((40,54,26),(121,115,213),(238,148,45),(204,112,18),(155,192,100),(36,90,155),(29,36,55),(24,147,136),(144,20,23),(227,200,72)),6:((25,65,167),(101,172,153),(183,87,60),(22,117,195),(80,241,405),(217,89,9),(31,56,560),(200,174,696),(117,155,441),(35,185,376),(74,94,8)),7:((153,59,1903),(10,38,670),(178,228,1793),(133,241,346),(49,10,1650),(73,189,641),(238,103,837),(59,21,1781),(230,201,1854),(25,188,1010),(189,149,1175),(156,23,2111)),8:((71,177,407),(163,39,3483),(44,202,2258),(42,64,1135),(225,145,5251),(117,174,5537),(97,130,3313),(238,140,868),(167,23,1275),(221,107,1435),(99,162,2837),(203,4,4630),(130,174,5027)),10:((138,220,22089),(14,33,19364),(166,132,5688),(20,42,4781),(212,21,40231),(50,218,33100),(130,141,52770),(41,207,32362),(84,99,46300),(66,158,41666),(57,206,50408),(142,34,42493),(49,211,58305),(34,67,35331)),12:((6,228,139642),(15,177,62630),(242,82,347213),(110,68,374991),(87,225,103565),(182,193,252864),(105,131,261095),(115,214,174076),(68,58,298961),(114,169,100847),(191,89,377527),(171,220,266505),(16,1,154086),(126,172,515076),(4,62,217949)),14:((129,33,1670017),(181,230,1895949),(10,12,4679135),(207,111,3645298),(136,212,3337365),(19,134,260513),(148,35,4505139),(163,192,4237411),(15,46,207740),(104,218,1783601),(53,187,3240415),(192,211,2888145),(133,61,1510304),(71,67,276640),(81,128,3610365),(114,125,4711205)),16:((215,14,7731252),(47,5,39006523),(159,232,1002899),(61,87,19933977),(97,88,15397033),(27,173,18121150),(104,159,13483020),(166,179,34831763),(95,25,25539912),(103,138,18855016),(9,205,23902622),(112,104,39463542),(137,57,36538925),(15,133,273512),(237,144,21727104),(164,149,20027894),(229,60,34871237)),}

def digit(word: int, coordinate: int) -> int:
    return (word // 3**coordinate) % 3

def predicted_rank(c: int) -> int:
    return (25*c + (c+8)-1)//(c+8)

def add(x:tuple[int,int],y:tuple[int,int])->tuple[int,int]:
    a,b=x; c,d=y
    one=(a&~(c|d))|(c&~(a|b))|(b&d)
    two=(b&~(c|d))|(d&~(a|b))|(a&c)
    assert one&two == 0
    return one,two

def neg(x:tuple[int,int])->tuple[int,int]:
    return x[1],x[0]

def tangent(c: int, triples) -> tuple[list[tuple[int,int]],int]:
    n=25*c
    stride=c+10
    cols=len(triples)*stride
    assert len(triples)==predicted_rank(c)
    rows=[]
    for i in range(5):
        for j in range(5):
            for k in range(c):
                o=t=0
                for z,(X,Y,Z) in enumerate(triples):
                    assert X<3**5 and Y<3**5 and Z<3**c
                    x=digit(X,i); y=digit(Y,j); zz=digit(Z,k)
                    for value,col in (
                        (y*zz%3,z*stride+i),
                        (x*zz%3,z*stride+5+j),
                        (x*y%3,z*stride+10+k),
                    ):
                        if value==1: o|=1<<col
                        if value==2: t|=1<<col
                assert o&t == 0
                rows.append((o,t))
    assert len(rows)==n
    return rows,cols

def certify(rows: list[tuple[int,int]], cols: int):
    n=len(rows)
    augmented=[(one|(1<<(cols+i)),two)
               for i,(one,two) in enumerate(rows)]
    pivots=[]
    rank=0
    for col in range(cols):
        if rank==n:break
        bit=1<<col
        ix=next((i for i in range(rank,n)
                 if (augmented[i][0]|augmented[i][1])&bit),None)
        if ix is None: continue
        augmented[rank],augmented[ix]=augmented[ix],augmented[rank]
        if augmented[rank][1]&bit:
            augmented[rank]=neg(augmented[rank])
        assert augmented[rank][0]&bit
        for i in range(n):
            if i==rank:continue
            row=augmented[i]
            if row[0]&bit:
                augmented[i]=add(row,neg(augmented[rank]))
            elif row[1]&bit:
                augmented[i]=add(row,augmented[rank])
        pivots.append(col)
        rank+=1
    assert rank==n, f"rank {rank} != {n}"
    mask=(1<<n)-1
    inv=[((augmented[i][0]>>cols)&mask,
          (augmented[i][1]>>cols)&mask) for i in range(n)]
    # Independent multiplication of the ORIGINAL A by the computed B:
    # each row is a GF3 linear combination of right-inverse pivot rows.
    for i,(one,two) in enumerate(rows):
        result=(0,0)
        for j,pivot in enumerate(pivots):
            bit=1<<pivot
            if one&bit: result=add(result,inv[j])
            elif two&bit: result=add(result,neg(inv[j]))
        assert result==(1<<i,0),f"AB != I at row {i}"
    return rank,n*n

def main():
    assert list(FACTORS)==[5,6,7,8,10,12,14,16]
    total=0
    for c,points in FACTORS.items():
        rows,cols=tangent(c,points)
        rank,checks=certify(rows,cols)
        total+=checks
        print(f"GF3_FINITE_CERTIFICATE 5x5x{c}: "
              f"matrix={len(rows)}x{cols} rank={rank} "
              f"right_inverse_entries={checks}",flush=True)
    blocks={}
    for c in range(5,17):
        blocks.setdefault(predicted_rank(c),[]).append(c)
    assert blocks=={
        10:[5],11:[6],12:[7],13:[8],14:[9,10],
        15:[11,12],16:[13,14],17:[15,16],
    }
    assert total==543750
    print("FIVE_FIVE_ALL_RECTANGULAR_FORMATS_COVERED; "
          f"total_right_inverse_entries={total}",flush=True)
    print("FORMAL_LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED",flush=True)

if __name__=="__main__":
    main()
