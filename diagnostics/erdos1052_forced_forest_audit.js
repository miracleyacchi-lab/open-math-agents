// Exact finite H2 forced-forest audit; Node.js, no dependencies.
// No unresolved cofactor is presumed prime. Run: node diagnostics/erdos1052_forced_forest_audit.js
function audit(){
const B=100000,L=512;
const spf=new Int32Array(B+2),pr=[];
for(let i=2;i<=B+1;i++){if(!spf[i]){spf[i]=i;pr.push(i)}for(let p of pr){if(p>spf[i]||i*p>B+1)break;spf[i*p]=p}}
function fac(n){let r=[];if(n<=B+1){while(n>1){let p=spf[n],k=0;while(n%p===0){n/=p;k++}r.push([p,k])}return r}
if(n>B*B+1||!Number.isSafeInteger(n))throw Error("factor bound exceeded");
for(let p of pr){if(p*p>n)break;if(n%p)continue;let k=0;while(n%p===0){n/=p;k++}r.push([p,k])}if(n>1)r.push([n,1]);return r}
function modpow(b,e,m){let z=1n,x=BigInt(b)%m;for(;e;e=Math.floor(e/2)){if(e%2)z=z*x%m;x=x*x%m}return z}
function orders(b){const out=Array.from({length:L+1},()=>[]);for(let p of pr){if(p===2||p===5||p>B)continue;let d=p-1;for(let [q] of fac(d))while(d%q===0&&modpow(b,d/q,BigInt(p))===1n)d/=q;if(d%2)continue;let h=d/2;if(modpow(b,h,BigInt(p))!==BigInt(p-1))throw Error("order certificate");for(let k=h;k<=L;k+=d)out[k].push(p)}return out}
function close(b,d,roots){let N=BigInt(b)**BigInt(d)+1n,rest=N,two=0,five=0;for(let p of [2,5])while(rest%BigInt(p)===0n){rest/=BigInt(p);if(p===2)two++;else five++}
let parents=new Map(),queue=[],error=null;
function add(p,k,parent){if(k!==1||parents.has(p)){error="collision";return}parents.set(p,parent);queue.push(p)}
for(let p of roots){let k=0;while(rest%BigInt(p)===0n){rest/=BigInt(p);k++}if(!k)throw Error("order bug");add(p,k,0)}
// All prime divisors <= B have now been removed. A remaining cofactor
// <= B^2 is necessarily prime (otherwise a divisor <= B would remain).
if(rest>1n&&rest<=BigInt(B)*BigInt(B)){add(Number(rest),1,0);rest=1n}
if(b===5&&queue.some(p=>p!==3&&p%3!==1))error="five_source_mod_three";
for(let i=0;i<queue.length&&!error;i++){let p=queue[i];for(let [q,k] of fac(p+1)){if(q===2)two+=k;else if(q===5)five+=k;else add(q,k,p)}}
return {d,complete:rest===1n,parents,queue,two,five,error,rest}
}
const roots2=orders(2),roots5=orders(5);
const A=Array.from({length:L+1},(_,d)=>d?close(2,d,roots2[d]):null), E=Array.from({length:L+1},(_,d)=>d?close(5,d,roots5[d]):null);
const D=[5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38],R=[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32];
const af=a=>a%6!==3&&a%6!==5&&a%10!==5&&a%14!==7&&R.every(r=>a%2**(r+1)!==2**r);
const ef=e=>e>=41&&e%8!==0&&(e%2===0||e%6===1)&&D.every(d=>e%(2*d)!==d)&&[11497,18013,11071].every(q=>e%q!==0);
function assess(a,e){
let x=A[a],y=E[e];if(x.error||y.error)return x.error==="five_source_mod_three"||y.error==="five_source_mod_three"?"five_source_mod_three":"within_source_collision";
if(x.queue.some(p=>y.parents.has(p)))return "cross_forest_collision";
let ps=x.queue.concat(y.queue);if(e%2&&ps.some(p=>p%3===2))return "odd_e_residue";
let t=x.two+y.two,f=x.five+y.five;if(t>a+1||f>e)return "valuation_budget";
let num=(2n**BigInt(a)+1n)*(5n**BigInt(e)+1n),den=(2n**BigInt(a))*(5n**BigInt(e));for(let p of ps){num*=BigInt(p+1);den*=BigInt(p)}
if(num>2n*den)return "abundance_excess";
if(x.complete&&y.complete)return t===a+1&&f===e&&num===2n*den?"exact_solution":"complete_forest_not_balanced";
let remaining=a+1-t;
if(remaining===0)return "no_two_budget_for_missing_root";
// If both forests have not been completely factored, each missing
// support prime uses >=1 unit of the remaining 2-adic budget.
// Overestimate its abundance by choosing the smallest eligible primes;
// eligibility here is ONLY a necessary condition, not a sufficiency test.
let used=new Set(ps),k=0,nn=num,dd=den;
for(let p of pr){if(p===2||p===5||used.has(p)||(e%2&&p%3===2))continue;
let fs=fac(p+1);
if(fs.some(([q,v])=>q!==2&&q!==5&&(v>1||used.has(q)||(e%2&&q%3===2))))continue;
if(fs.some(([q,v])=>(q===2&&v>remaining)||(q===5&&v>e-f)))continue;
nn*=BigInt(p+1);dd*=BigInt(p);if(++k===remaining)break;
}
if(k===remaining&&nn<2n*dd)return "abundance_upper_bound";
return "unresolved";
}
// Regression: the fifth known unitary-perfect number has a=18,e=4;
// also test exact smaller cases with e=1 (outside H2).
const regressions=[[18,4],[2,1],[6,1]].map(([a,e])=>({a,e,result:assess(a,e)}));
if(regressions.some(x=>x.result!=="exact_solution"))throw Error("known UPN regression failed");
let counts={},surv=[],completeGood=[],unresolvedByParity={odd:0,even:0};
function hit(k){counts[k]=(counts[k]||0)+1}
for(let a=1;a<=L;a++)if(af(a))for(let e=41;e<=L;e++)if(ef(e)){
hit("displayed_H2_pairs");let result=assess(a,e);hit(result);
if(result==="exact_solution")completeGood.push([a,e]);
if(result==="unresolved"){unresolvedByParity[e%2?"odd":"even"]++;let x=A[a],y=E[e];if(surv.length<20)surv.push({a,e,known:x.queue.length+y.queue.length,t:x.two+y.two,f:x.five+y.five,complete2:x.complete,complete5:y.complete})}
}
return {B,L,counts,unresolvedByParity,regressions,surv,completeGood};
}
console.log(JSON.stringify(audit(),null,2));
