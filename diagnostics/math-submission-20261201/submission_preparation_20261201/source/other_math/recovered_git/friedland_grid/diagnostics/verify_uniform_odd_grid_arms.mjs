// Exact finite checks for the all-odd-d construction. No dependencies.
function audit(){
  const mod=(x,p)=>((x%p)+p)%p;
  function inverse(x,p){let a=x,b=p,u=1,v=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1)throw Error("nonunit");return mod(u,p)}
  function rank(rows,p){
    const A=rows.map(r=>Int32Array.from(r,x=>mod(x,p))),m=A.length,n=A[0].length;let r=0;
    for(let j=0;j<n&&r<m;j++){
      let i=r;while(i<m&&!A[i][j])i++;if(i===m)continue;
      [A[r],A[i]]=[A[i],A[r]];let u=inverse(A[r][j],p);
      for(let k=j;k<n;k++)A[r][k]=A[r][k]*u%p;
      for(let i=r+1;i<m;i++){let q=A[i][j];if(!q)continue;for(let k=j;k<n;k++)A[i][k]=mod(A[i][k]-q*A[r][k],p)}
      r++;
    }return r;
  }
  const E=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
  const A3=[[[0,1],[1,1,1]],[[1,1],[1,1,0]],[[1,0],[1,0,1]]];
  const B3=[[[1,0],[0,0,1]],[[1,1],[0,1,0]],[[0,1],[1,0,0]]];
  function pairMatrix(U,V,d){return Array.from({length:4*d},(_,r)=>{let k=r>>2,i=(r>>1)&1,j=r&1;return [...U.flatMap(([b,c])=>[0,1].map(t=>+(i===t)*b[j]*c[k])),...V.flatMap(([a,c])=>[0,1].map(t=>+(j===t)*a[i]*c[k]))]})}
  const P=pairMatrix(A3,B3,3);
  if(rank(P,2)!==12)throw Error("pair-3 witness");
  let aug=P.map((r,i)=>[...r,...E(12,i)]);
  for(let j=0;j<12;j++){let i=j;while(!aug[i][j])i++;[aug[j],aug[i]]=[aug[i],aug[j]];for(let i=0;i<12;i++)if(i!==j&&aug[i][j])aug[i]=aug[i].map((x,k)=>x^aug[j][k])}
  const inv=aug.map(r=>r.slice(12));
  if(P.some((r,i)=>inv[0].some((_,j)=>r.reduce((s,x,k)=>s^(x&inv[k][j]),0)!==+(i===j))))throw Error("pair-3 inverse");
  const results=[{pair3_matrix:P,pair3_inverse:inv,rank:12,field:2}];
  function config(d,random){
    let h=(d-1)/2,blocks=Array.from({length:h},(_,i)=>[2*i,2*i+1]);blocks.push([d-1]);
    let U=[],V=[],p=Array.from({length:d},(_,i)=>+(i%2===0)),q=p.slice();
    let st=12345+d*101;const rnd=()=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return st%1009};
    const group=(j,axis)=>{
      let ids=blocks[j];
      if(j===h)return Array.from({length:h},(_,i)=>[E(d,d-1),E(d,(axis===0?0:h)+i)]);
      if(random)return Array.from({length:d},()=>[Array.from({length:d},(_,i)=>ids.includes(i)?rnd():0),Array.from({length:d},rnd)]);
      let long=Array.from({length:h},(_,i)=>(axis===0?0:h)+i);long.push(d-1);
      return [...long.filter(k=>k!==(axis===0?j:h+j)).map(k=>[E(d,ids[0]),E(d,k)]),...long.map(k=>[E(d,ids[1]),E(d,k)])];
    };
    for(let j=0;j<=h;j++){U.push(group(j,0));V.push(group(j,1))}
    return {d,h,blocks,U,V,p,q};
  }
  function test(D,p,onlyCross){
    let {d,h,blocks,U,V}=D,rows=[],cols=[],pairRanks=[];
    const uv=(i,j)=>[...U[j].flatMap(([b,c])=>blocks[i].map(t=>[0,t,b,c])),...V[i].flatMap(([a,c])=>blocks[j].map(t=>[1,t,a,c]))];
    const rowset=(i,j)=>blocks[i].flatMap(x=>blocks[j].flatMap(y=>Array.from({length:d},(_,k)=>[x,y,k])));
    const val=([i,j,k],[axis,t,b,c])=>axis===0?+(t===i)*b[j]*c[k]:+(t===j)*b[i]*c[k];
    for(let i=0;i<=h;i++)for(let j=0;j<=h;j++){
      let R=rowset(i,j),C=uv(i,j);
      if(i<h&&j<h){
        if(!onlyCross){let m=R.map(r=>C.map(c=>val(r,c))),r=rank(m,p);if(r!==4*d)return {fail:[i,j,r]};pairRanks.push(r)}
      }else{rows.push(...R.map(r=>[i,j,r]));cols.push(...C.map(c=>[i,j,c]))}
    }
    const M=rows.map(([i,j,r])=>[...cols.map(([a,b,c])=>a===i&&b===j?val(r,c):0),...Array.from({length:d},(_,k)=>+(k===r[2])*D.p[r[0]]*D.q[r[1]])]);
    let rr=rank(M,p);if(rr!==M.length)return {fail:["cross",rr,M.length]};
    return {crossRank:rr,crossCols:M[0].length,pairCount:pairRanks.length,pairRank:pairRanks[0]??null};
  }
  for(const d of [3,5,7,9,11,13,15,17]){
    let C=test(config(d,false),2,true);if(C.fail)throw Error(JSON.stringify(C));
    let G=test(config(d,true),1009,false);if(G.fail)throw Error(JSON.stringify(G));
    results.push({d,groups:(d*d-1)/2,crossWitnessGF2:C,simultaneousGF1009:G});
  }
  return results;
}
console.log(JSON.stringify(audit(),null,2));
