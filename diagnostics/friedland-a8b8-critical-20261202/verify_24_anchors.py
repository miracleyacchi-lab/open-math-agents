#!/usr/bin/env python3
"""Independent exact verification of 24 anchor tangent matrices of 8x8xc.
GF(3): integer bitsets with LSB-first pivots, not search order.
GF(5): optional C++ forward column elimination of the *literal* factors.
Only finite arithmetic; the projection and geometric dimension theorem are
explained in the accompanying paper. NOT official Lean acceptance.
"""
import argparse, json, pathlib, subprocess, tempfile, hashlib

def mod3_add(a1,a2,b1,b2):
 a0=~(a1|a2);b0=~(b1|b2)
 return (a1&b0)|(a0&b1)|(a2&b2),(a2&b0)|(a0&b2)|(a1&b1)

def gf3_rank_lsb(c,points):
 step=16+c;basis={}
 X=[[x//3**i%3 for i in range(8)] for x,y,z in points]
 Y=[[y//3**j%3 for j in range(8)] for x,y,z in points]
 Z=[[z//3**k%3 for k in range(c)] for x,y,z in points]
 for i in range(8):
  for j in range(8):
   for k in range(c):
    ones=twos=0
    for t in range(len(points)):
     off=t*step
     for col,coeff in ((off+i,Y[t][j]*Z[t][k]%3),
                       (off+8+j,X[t][i]*Z[t][k]%3),
                       (off+16+k,X[t][i]*Y[t][j]%3)):
      if coeff==1:ones|=1<<col
      elif coeff==2:twos|=1<<col
    while ones|twos:
     pp=(ones|twos)&-(ones|twos)
     pivot=pp.bit_length()-1
     old=basis.get(pivot)
     if old is None:
      if twos&pp:ones,twos=twos,ones
      basis[pivot]=(ones,twos)
      break
     a,b=old
     if ones&pp:ones,twos=mod3_add(ones,twos,b,a)
     else:ones,twos=mod3_add(ones,twos,a,b)
 return len(basis)

def check(path,cpp):
 data=json.loads(path.read_text(encoding='utf-8'))
 anchors=data['anchors']; plateaus=data['rank_plateaus']
 assert len(anchors)==len(plateaus)==24
 assert all(p['p'] in (3,5) for p in anchors)
 expected=[]; lo=8
 for case,block in zip(anchors,plateaus):
  c=case['c'];p=case['p'];points=case['factors'];r=case['r']
  assert block['c_max']==c and block['c_min']==lo and block['r']==r and block['field']==p
  assert all((64*v+v+13)//(v+14)==r for v in range(lo,c+1))
  assert case['rows']==64*c and case['cols']==r*(16+c) and len(points)==r
  if p==3:
   assert all(len(row)==3 and 0<=row[0]<3**8 and 0<=row[1]<3**8 and 0<=row[2]<3**c for row in points)
   actual=gf3_rank_lsb(c,points)
  else:
   assert c==42
   assert all(len(x)==8 and len(y)==8 and len(z)==c and all(isinstance(q,int) and 0<=q<5 for q in x+y+z) for x,y,z in points)
   with tempfile.TemporaryDirectory() as tdir:
    tdir=pathlib.Path(tdir);txt=tdir/'factors.txt';exe=tdir/'check'
    txt.write_text('\n'.join(' '.join(map(str,x+y+z)) for x,y,z in points)+'\n')
    subprocess.run(['g++','-O3','-std=c++17',str(cpp),'-o',str(exe)],check=True)
    out=subprocess.run([str(exe),str(txt)],text=True,capture_output=True,check=True)
    assert 'GF5_8_8_42_INDEPENDENT_FORWARD_RANK 2688 / 2688' in out.stdout
    actual=2688
  assert actual==64*c,(c,actual)
  print('EXACT_ANCHOR',c,'p',p,'r',r,'rank',actual,'rows',64*c,'cover',f'{lo}..{c}',flush=True)
  expected.extend(range(lo,c+1));lo=c+1
 assert expected==list(range(8,49))
 assert (64*49+49+13)//(49+14)==50
 print('ALL_24_ANCHORS_EXACTLY_VERIFIED; 41 strict interior widths covered',flush=True)
 print('CRITICAL_BOUNDARY_WIDTH49_FOLLOWS_SEPARATELY_FROM_KNOWN_THEOREM',flush=True)
 print('SOURCE_SHA256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
 print('NO_LEAN_KERNEL_ACCEPTANCE_CLAIMED',flush=True)

if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument('--data',type=pathlib.Path,default=pathlib.Path(__file__).with_name('friedland_a8b8_critical_band_24_anchors.json'))
 parser.add_argument('--cpp',type=pathlib.Path,default=pathlib.Path(__file__).with_name('friedland_a8b8_42_gf5_independent.cpp'))
 a=parser.parse_args();check(a.data,a.cpp)