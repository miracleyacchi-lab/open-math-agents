#!/usr/bin/env node
// Reproducible exact GF(3) base and growth gadgets. No external dependencies.
// Usage: node diagnostics/certify_grid_d7_d11.mjs [--emit-dir DIRECTORY]
// Every actual factor row and right inverse is reconstructed independently.
import {mkdirSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function add(x,y){let [a,b]=x,[c,d]=y;return [(a&~(c|d))|(c&~(a|b))|(b&d),(b&~(c|d))|(d&~(a|b))|(a&c)]}

function neg(x){return [x[1],x[0]]}

function make(d,a,seed,gadget){
  let st=seed>>>0;
  const rnd=()=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return (st>>>8)%3};
  const vec=n=>Array.from({length:n},rnd),e=n=>Array.from({length:n},(_,i)=>i===0?1:0);
  let g=gadget?(d*d-1)/2:(a*(d*d-1)+2)/(2*d);
  if(!Number.isInteger(g)||g<1)throw Error("invalid group count");
  let U=[],V=[];
  if(!gadget){U.push([e(d),e(a)]);V.push([e(d),e(a)]);}
  while(U.length<g){U.push([vec(d),vec(a)]);V.push([vec(d),vec(a)]);}
  let cols=2*d*g+a,rows=[];
  const put=(r,c,v)=>{if(v)r[v-1]|=1n<<BigInt(c)};
  // The row order exactly matches SixSliceCertificate.squareCode a d.
  for(let k=0;k<a;k++)for(let i=0;i<d;i++)for(let j=0;j<d;j++){
    let row=[0n,0n];
    for(let l=0;l<g;l++){
      put(row,l*d+i,U[l][0][j]*U[l][1][k]%3);
      put(row,g*d+l*d+j,V[l][0][i]*V[l][1][k]%3);
    }
    if(i===0&&j===0)put(row,2*d*g+k,1);
    if(row[0]&row[1])throw Error("overlapping bit planes");
    rows.push(row);
  }
  // Full tangent points: long axis first. Only the indicated arm variations
  // are nonzero, and the distinguished point supplies only the long variation.
  const points=[...U.map(([b,c])=>[...c,...Array(d).fill(0),...b]),
    ...V.map(([p,c])=>[...c,...p,...Array(d).fill(0)]),
    [...Array(a).fill(0),...e(d),...e(d)]];
  const fullCol=j=>j<g*d?Math.floor(j/d)*(a+2*d)+a+j%d:
    j<2*g*d?(g+Math.floor((j-g*d)/d))*(a+2*d)+a+d+(j-g*d)%d:
    2*g*(a+2*d)+j-2*g*d;
  // Verify the actual full tangent rows against the restricted columns,
  // including that every omitted full tangent column is zero.
  const colMap=new Map(Array.from({length:cols},(_,j)=>[fullCol(j),j]));
  if(colMap.size!==cols)throw Error("column map not injective");
  for(let k=0;k<a;k++)for(let i=0;i<d;i++)for(let j=0;j<d;j++){
    let row=rows[(k*d+i)*d+j];
    for(let t=0;t<points.length;t++){
      const P=points[t],x=P[k],y=P[a+i],z=P[a+d+j];
      const nonzero=[[t*(a+2*d)+k,y*z%3],[t*(a+2*d)+a+i,x*z%3],[t*(a+2*d)+a+d+j,x*y%3]];
      for(const [full,v] of nonzero){
        const small=colMap.get(full);
        if(small===undefined){if(v!==0)throw Error("omitted nonzero tangent column");}
        else{
          const mask=1n<<BigInt(small),actual=(row[0]&mask)?1:(row[1]&mask)?2:0;
          if(actual!==v)throw Error("actual tangent coefficient mismatch");
        }
      }
    }
  }
  return {rows,cols,g,points,fullCol};
}

function verify(rows,c){
  const n=rows.length,aug=rows.map((x,i)=>[x[0]|(1n<<BigInt(c+i)),x[1]]),piv=[];
  let rank=0;
  for(let j=0;j<c&&rank<n;j++){
    let bit=1n<<BigInt(j),p=rank;
    while(p<n&&((aug[p][0]|aug[p][1])&bit)===0n)p++;
    if(p===n)continue;
    [aug[rank],aug[p]]=[aug[p],aug[rank]];
    if(aug[rank][1]&bit)aug[rank]=neg(aug[rank]);
    let v=aug[rank],nv=neg(v);
    for(let i=0;i<n;i++){
      if(i===rank)continue;
      if(aug[i][0]&bit)aug[i]=add(aug[i],nv);
      else if(aug[i][1]&bit)aug[i]=add(aug[i],v);
    }
    piv.push(j);rank++;
  }
  if(rank<n)throw Error("rank deficient: "+rank+"/"+n);
  let B=aug.map(x=>[x[0]>>BigInt(c),x[1]>>BigInt(c)]);
  for(let i=0;i<n;i++){
    let s=[0n,0n];
    for(let k=0;k<n;k++){
      let b=1n<<BigInt(piv[k]);
      if(rows[i][0]&b)s=add(s,B[k]);
      else if(rows[i][1]&b)s=add(s,neg(B[k]));
    }
    if(s[0]!==1n<<BigInt(i)||s[1]!==0n)throw Error("inverse mismatch");
  }
  let inverse=Array.from({length:c},()=>[0n,0n]);
  for(let i=0;i<n;i++)inverse[piv[i]]=B[i];
  return {rank,identity:n*n,inverse};
}

function leanCertificate(d,a,gadget,D,V){
  const g=D.g,r=2*g+1,ns=`D${d}${gadget?"Increment":"Base"}`;
  const inverse=Array.from({length:r*(a+2*d)},()=>[0n,0n]);
  for(let j=0;j<D.cols;j++)inverse[D.fullCol(j)]=V.inverse[j];
  const points="#["+D.points.map(p=>"#["+p.join(",")+"]").join(",\n")+"]";
  const hex=x=>"0x"+x.toString(16);
  const cert="#["+inverse.map(([p,q])=>`(${hex(p)},${hex(q)})`).join(",\n")+"]";
  let checks=[],names=[];
  for(let k=0;k<a;k++)for(let i=0;i<d;i++){
    const name=`check_${k}_${i}`;names.push(name);
    checks.push(`set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ${name} : ∀ j : Fin ${d},
    imageRow ${a} ${d} ${d} ${r} x y z inverse ${k} ${i} j.val =
      (2 ^ (squareCode ${a} ${d} (${k},${i},j)).val, 0) := by
  decide +kernel`);
  }
  return `namespace SixSliceCertificate.${ns}
open SixSliceTensor
private def points : Array (Array ℕ) := ${points}
private def cert : Array Packed := ${cert}
private def x (t i : ℕ) : ℕ := (points[t]?.getD #[])[i]?.getD 0
private def y (t j : ℕ) : ℕ := (points[t]?.getD #[])[${a}+j]?.getD 0
private def z (t k : ℕ) : ℕ := (points[t]?.getD #[])[${a+d}+k]?.getD 0
private def inverse (j : ℕ) : Packed := cert[j]?.getD (0,0)

${checks.join("\n\n")}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid : ∀ s : Fin ${a} × Fin ${d} × Fin ${d},
    imageRow ${a} ${d} ${d} ${r} x y z inverse s.1.val s.2.1.val s.2.2.val =
      (2 ^ (squareCode ${a} ${d} s).val, 0) := by
  rintro ⟨k,i,j⟩
  fin_cases k <;> fin_cases i
${names.map(n=>`  · exact ${n} j`).join("\n")}

theorem full_tangent : SixSliceCertificate.covers
    (fun (t : Fin ${r}) (k : Fin ${a}) => (x t.val k.val : ℂ))
    (fun (t : Fin ${r}) (i : Fin ${d}) => (y t.val i.val : ℂ))
    (fun (t : Fin ${r}) (j : Fin ${d}) => (z t.val j.val : ℂ)) := by
  exact covers_of_rank (checked id (fun s => (squareCode ${a} ${d} s).val)
    (fun _ _ h => (squareCode ${a} ${d}).injective (Fin.ext h)) x y z inverse valid)

#print axioms full_tangent

private def e : Fin ${g} ⊕ (Fin ${g} ⊕ Fin 1) ≃ Fin ${r} :=
  sumCode (Equiv.refl _) (sumCode (Equiv.refl _) (Equiv.refl _))
private def B (l : Fin ${g}) (j : Fin ${d}) : ℂ := z (e (.inl l)).val j.val
private def C (l : Fin ${g}) (k : Fin ${a}) : ℂ := x (e (.inl l)).val k.val
private def A (l : Fin ${g}) (i : Fin ${d}) : ℂ := y (e (.inr (.inl l))).val i.val
private def E (l : Fin ${g}) (k : Fin ${a}) : ℂ := x (e (.inr (.inl l))).val k.val

private theorem uZero : ∀ (l : Fin ${g}) (i : Fin ${d}), y (e (.inl l)).val i.val = 0 := by
  decide +kernel
private theorem vZero : ∀ (l : Fin ${g}) (j : Fin ${d}), z (e (.inr (.inl l))).val j.val = 0 := by
  decide +kernel
private theorem wZero : ∀ k : Fin ${a}, x (e (.inr (.inr 0))).val k.val = 0 := by
  decide +kernel
private theorem pivotY : ∀ i : Fin ${d}, y (e (.inr (.inr 0))).val i.val =
    (if i.val = 0 then 1 else 0) := by
  decide +kernel
private theorem pivotZ : ∀ j : Fin ${d}, z (e (.inr (.inr 0))).val j.val =
    (if j.val = 0 then 1 else 0) := by
  decide +kernel

theorem arms : SixSliceTensor.Grid.ArmSpan
    (fun i : Fin ${d} => if i.val=0 then (1 : ℂ) else 0)
    (fun j : Fin ${d} => if j.val=0 then (1 : ℂ) else 0) B C A E := by
  have hY (l : Fin ${g}) (i : Fin ${d}) :
      (y (e (.inl l)).val i.val : ℂ) = 0 := by
    rw [uZero l i,Nat.cast_zero]
  have hZ (l : Fin ${g}) (j : Fin ${d}) :
      (z (e (.inr (.inl l))).val j.val : ℂ) = 0 := by
    rw [vZero l j,Nat.cast_zero]
  have hX (k : Fin ${a}) : (x (e (.inr (.inr 0))).val k.val : ℂ) = 0 := by
    rw [wZero k,Nat.cast_zero]
  have hP : (fun i : Fin ${d} => (y (e (.inr (.inr 0))).val i.val : ℂ)) =
      (fun i : Fin ${d} => if i.val=0 then (1 : ℂ) else 0) := by
    funext i
    rw [pivotY i]
    by_cases h : i.val=0 <;> simp [h]
  have hQ : (fun j : Fin ${d} => (z (e (.inr (.inr 0))).val j.val : ℂ)) =
      (fun j : Fin ${d} => if j.val=0 then (1 : ℂ) else 0) := by
    funext j
    rw [pivotZ j]
    by_cases h : j.val=0 <;> simp [h]
  have H := arms_of_covers e hY hZ hX full_tangent
  rw [hP,hQ] at H
  exact H

#print axioms arms
${gadget ? "" : `
private theorem center_a_nat : ∀ i : Fin ${d}, y (e (.inr (.inl 0))).val i.val =
    (if i.val=0 then 1 else 0) := by decide +kernel
private theorem center_b_nat : ∀ j : Fin ${d}, z (e (.inl 0)).val j.val =
    (if j.val=0 then 1 else 0) := by decide +kernel
private theorem center_long_nat : ∀ k : Fin ${a},
    x (e (.inl 0)).val k.val = x (e (.inr (.inl 0))).val k.val := by decide +kernel

theorem center_a : A 0 = (fun i : Fin ${d} => if i.val=0 then (1 : ℂ) else 0) := by
  funext i
  unfold A
  rw [center_a_nat i]
  by_cases h : i.val=0 <;> simp [h]
theorem center_b : B 0 = (fun j : Fin ${d} => if j.val=0 then (1 : ℂ) else 0) := by
  funext j
  unfold B
  rw [center_b_nat j]
  by_cases h : j.val=0 <;> simp [h]
theorem center_long : C 0 = E 0 := by
  funext k
  unfold C E
  rw [center_long_nat k]
`}
end SixSliceCertificate.${ns}
`;
}
const configs=[[7,9,1,false],[7,7,1,true],[11,13,8,false],[11,11,1,true]];
const emit=process.argv.indexOf("--emit-dir");
if(emit>=0&&!process.argv[emit+1])throw Error("missing output directory");
for(const [d,a,seed,gadget] of configs){
 const D=make(d,a,seed,gadget),V=verify(D.rows,D.cols);
 console.log(JSON.stringify({d,a,gadget,seed,g:D.g,rows:V.rank,cols:D.cols,identity:V.identity}));
 if(emit>=0){
   const dir=process.argv[emit+1];mkdirSync(dir,{recursive:true});
   writeFileSync(join(dir,`GridD${d}${gadget?"Increment":"Base"}.lean.in`),leanCertificate(d,a,gadget,D,V));
 }
}
console.log("GRID_D7_D11_ACTUAL_TANGENT_RIGHT_INVERSES_EXACT");
