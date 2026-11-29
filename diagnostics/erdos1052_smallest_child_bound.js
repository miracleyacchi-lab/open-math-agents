// Exact smallest-child path bound for odd e. No dependencies.
// Run: node diagnostics/erdos1052_smallest_child_bound.js
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function Q(a,b=1){a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]}
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>Q(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
const prod=xs=>xs.reduce(mul,Q(1));
const dec=x=>{let t=x[0]*1000000000000n/x[1];return (t/1000000000000n)+'.'+String(t%1000000000000n).padStart(12,'0')};
const primeCache=new Map();
function prime(n){if(primeCache.has(n))return primeCache.get(n);if(!Number.isSafeInteger(n))throw Error("unsafe");
let ok=n>=2;for(let d=2;ok&&d*d<=n;d++)if(n%d===0)ok=false;
primeCache.set(n,ok);return ok}
function factor(n){let out=[];for(let d=2;d*d<=n;d++)if(n%d===0){let v=0;while(n%d===0){n/=d;v++}out.push([d,v])}if(n>1)out.push([n,1]);return out}
const B=q=>Q(q+1,q-1), f=q=>Q(q+1,q);
const U=16,V=8,K=80,D=5,C=1000000;
const leaves=[];
for(let u=1;u<U;u++)for(let v=0;v<V;v++){
 let q=2**u*5**v-1;if(q%3===1&&prime(q))leaves.push(q)}
leaves.sort((a,b)=>a-b);
if(new Set(leaves).size!==leaves.length)throw Error("duplicate leaves");
const S=add(Q(5,2n**BigInt(U-1)),Q(1,5n**BigInt(V-1)));
const tail=div(Q(1),sub(Q(1),S));
const kf=new Map();for(let k=2;k<K;k+=6)kf.set(k,factor(k));
let totalNodes=0;
function bound(exclude){
 const memo=new Map();
 function path(q,d){
  if(q===exclude)return Q(1); // used only for an absent leaf; absent interior parents are skipped
  if(d===0||q>C)return B(q);
  let key=q+':'+d;if(memo.has(key))return memo.get(key);
  let best=B(K*q-1);
  for(let k=2;k<K;k+=6){
   let p=k*q-1;if(p===exclude||k%q===0)continue;
   // Select the smallest ordinary child; other ordinary prime factors
   // must be strictly larger, squarefree, 1 mod 3 and not excluded.
   if(kf.get(k).some(([r,v])=>r!==2&&r!==5&&(r<=q||r%3!==1||v!==1||r===exclude)))continue;
   if(prime(p)){let z=path(p,d-1);if(lt(best,z))best=z}
  }
  let z=mul(f(q),best);if(lt(B(q),z))throw Error("bad majorant");memo.set(key,z);return z;
 }
 let z=prod([Q(4,3),tail,...leaves.map(q=>path(q,D))]);totalNodes+=memo.size;return z;
}
const preForced=[3,7,19,31,79];
function v(n,p){let k=0;while(n%p===0){k++;n/=p}return k}
const w0=preForced.reduce((s,p)=>s+v(p+1,2),0);
const round2=n=>n+((2-n%4+4)%4);
const a0=round2(w0);
if(a0!==18)throw Error("unexpected a0");
const extra=[13,103,37,73,61,157,313,127,199,397,499];
const all=bound(-1),five=add(Q(1),Q(1,5n**41n)),two=add(Q(1),Q(1,2n**BigInt(a0)));
const tests=extra.map(p=>{
 if(!prime(p))throw Error("nonprime mandatory candidate");
 let x=prod([bound(p),two,five]);
 if(!lt(x,Q(2)))throw Error("not forced: "+p);
 return {p,upper_truncated:dec(x),exact_below_two:true};
});
const mandatory=[...preForced,...extra].sort((a,b)=>a-b);
const w2=mandatory.reduce((s,p)=>s+v(p+1,2),0);
const w5=mandatory.reduce((s,p)=>s+v(p+1,5),0);
if(w2!==38||w5!==7)throw Error("weight mismatch");
// The three all-a obstructions use exact root factors and collision witnesses.
for(const [d,q,p] of [[6,13,103],[26,157,313]]){
 if(!prime(q)||!prime(p)||!mandatory.includes(p)||(2n**BigInt(d)+1n)%BigInt(q)!==0n||(p+1)%q!==0)throw Error("source collision");
}
if(!prime(2113)||(2n**22n+1n)%2113n!==0n||(2113+1)%7!==0||(13+1)%7!==0||!mandatory.includes(13))throw Error("successor collision");
let result={U,V,K,D,C,leaves,tail_increment_sum:S.map(String),global_support_bound_truncated:dec(all),preForced,w0,a0,tests,mandatory,mandatory_v2_sum:w2,mandatory_v5_sum:w5,conditional_forbidden_divisors_a:[3,11,13],prime_tests:primeCache.size,memo_nodes:totalNodes,all_assertions_passed:true};
console.log(JSON.stringify(result,null,2));
