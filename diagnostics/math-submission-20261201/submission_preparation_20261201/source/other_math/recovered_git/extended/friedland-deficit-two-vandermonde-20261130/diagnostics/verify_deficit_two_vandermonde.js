// Exact GF(10007) diagnostic; no floating-point rank estimation.
function verify(){
"use strict";
const P=10007;
const mod=x=>((x%P)+P)%P;
function pow(a,n){let b=1;for(;n;n=Math.floor(n/2),a=mod(a*a))if(n%2)b=mod(b*a);return b}
function rank(A){let r=0;let m=A.length,n=A[0].length;
 for(let j=0;j<n&&r<m;j++){let i=r;while(i<m&&!A[i][j])i++;if(i===m)continue;[A[i],A[r]]=[A[r],A[i]];let inv=pow(A[r][j],P-2);for(let k=j;k<n;k++)A[r][k]=mod(A[r][k]*inv);for(i=r+1;i<m;i++){let t=A[i][j];if(t)for(let k=j;k<n;k++)A[i][k]=mod(A[i][k]-t*A[r][k]);}r++}return r}
const zero=n=>Array(n).fill(0);
const unit=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function mulRoot(a,t){let b=zero(a.length+1);for(let k=0;k<a.length;k++){b[k]=mod(b[k]-t*a[k]);b[k+1]=mod(b[k+1]+a[k]);}return b}
function parameters(n){
 let v=Array.from({length:n},(_,i)=>i+1), m=Math.floor(n/2);
 let w=v.map((_,i)=>n%2?(i<m?0:i===m?2:1):(i<m?0:1));
 for(let e=1;e<P;e++){
 let u=v.map((_,i)=>mod(1+w[i]*e+(i+1)*e*e));
 if(u.includes(0))continue;
 let lamb=u.flatMap((x,i)=>v.filter((_,j)=>j!==i).map(y=>mod(x*y)));
 if(new Set(lamb).size!==n*(n-1))continue;
 let qs=u.map((x,i)=>{let q=[1];for(let j=0;j<n;j++)if(j!==i){q=mulRoot(q,mod(x*v[j]));q=mulRoot(q,mod(u[j]*v[i]));}return q});
 let mat=Array.from({length:2*n},(_,i)=>qs.flatMap(q=>[q[i]??0,q[i-1]??0]));
 if(rank(mat)===2*n)return {u,v,e};
 }throw Error("no specialization "+n);
}
function factors(a,b,n){
 let r=a*b-a-b, F=[];
 for(let i=0;i<n;i++)F.push([unit(a,i),unit(b,i)]);
 if(n===2){for(let i=2;i<a;i++)for(let j=2;j<b;j++)F.push([unit(a,i),unit(b,j)]);}
 else {
 let {u,v}=parameters(n);
 for(let l=0;l<n*(n-3);l++)F.push([Array.from({length:a},(_,i)=>i<n?pow(u[i],l):0),Array.from({length:b},(_,i)=>i<n?pow(v[i],l):0)]);
 for(let i=n;i<a;i++)for(let j=0;j<n-1;j++){let y=unit(b,j);y[n-1]=P-1;F.push([unit(a,i),y]);}
 for(let j=n;j<b;j++)for(let i=0;i<n-1;i++){let x=unit(a,i);x[n-1]=P-1;F.push([x,unit(b,j)]);}
 for(let i=n;i<a;i++)for(let j=n;j<b;j++)F.push([unit(a,i),unit(b,j)]);
 if(F.length!==r)throw Error("count");
 }
 while(F.length<r)F.push([zero(a),zero(b)]);
 if(F.length!==r)throw Error("count");
 return F;
}
function local(a,b,F,ids){
 let n=ids.length,c=n-1,r=F.length;
 let Z=ids.map((_,s)=>s<c?unit(c,s):Array(c).fill(P-1));
 let A=[];
 for(let i=0;i<a;i++)for(let j=0;j<b;j++)for(let k=0;k<c;k++){
 let row=zero(r*c+n*(a+b));
 for(let t=0;t<r;t++)row[t*c+k]=mod(F[t][0][i]*F[t][1][j]);
 for(let s=0;s<n;s++){let [x,y]=F[ids[s]],z=Z[s][k];row[r*c+s*(a+b)+i]=mod(y[j]*z);row[r*c+s*(a+b)+a+j]=mod(x[i]*z);}
 A.push(row);
 }
 let got=rank(A),want=a*b*c;if(got!==want)throw Error(`local ${a} ${b} ${n}: ${got}/${want}`);return got;
}
let lines=[];
for(let n=3;n<=16;n++){let {e}=parameters(n);lines.push(`POLYNOMIAL_BASIS n=${n} rank=${2*n} epsilon=${e}`)}
for(const [a,b,n] of [[4,4,2],[4,4,3],[4,4,4],[4,7,4],[5,5,5],[5,8,5],[6,6,6],[6,9,6],[7,7,7],[8,8,8]]){
 let F=factors(a,b,n);lines.push(`EXPLICIT_LOCAL a=${a} b=${b} n=${n} r=${F.length} rank=${local(a,b,F,Array.from({length:n},(_,i)=>i))}`);
}
let state=92023;function rand(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%P;}
for(const [a,b] of [[4,4],[5,5],[6,6],[7,7],[8,8],[4,7],[5,8]]){
 let r=a*b-a-b,c=r-Math.ceil(r/a),groups=r-c,F=Array.from({length:r},()=>[Array.from({length:a},rand),Array.from({length:b},rand)]);
 let start=0,rows=0;
 for(let j=0;j<groups;j++){let n=Math.min(a,r-start-(groups-j-1));if(n>1)rows+=local(a,b,F,Array.from({length:n},(_,i)=>start+i));start+=n;}
 if(start!==r||rows!==a*b*c)throw Error("partition");
 lines.push(`COMMON_CONFIGURATION a=${a} b=${b} c=${c} r=${r} groups=${groups} rank=${rows}`);
}
return lines.join("\n")+"\n";
}
console.log(verify());
