// Global infinite-family abundance bound for the exact Erdős1052 H2 branch.
// Run node diagnostics/erdos1052_leaf_path_bound.js. No dependencies.
// All primality decisions use exhaustive trial division; all bounds rational.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function Q(a,b=1){a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]}
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>Q(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
const prod=xs=>xs.reduce(mul,Q(1));
const dec=x=>{let k=x[0]*1000000000n/x[1];return String(k/1000000000n)+"."+String(k%1000000000n).padStart(9,"0")};
const primeCache=new Map();
function prime(n){if(primeCache.has(n))return primeCache.get(n);
if(!Number.isSafeInteger(n))throw Error("unsafe integer");
let r=n>=2;for(let d=2;r&&d*d<=n;d++)if(n%d===0)r=false;
primeCache.set(n,r);return r}
const B=q=>Q(q+1,q-1), f=q=>Q(q+1,q);
const cache=new Map();
function path(q,d){if(!d||q>100000)return B(q);
let key=q+":"+d;if(cache.has(key))return cache.get(key);
// A parent p=k*q-1 is prime and 1 mod 3, so k=2 mod 6.
// Enumerate first four k. All k>=26 use generic monotone B.
let best=B(26*q-1);
for(let k of [2,8,14,20]){let p=k*q-1;if(prime(p)){let x=path(p,d-1);if(lt(best,x))best=x}}
let r=mul(f(q),best);if(lt(B(q),r))throw Error("path bound exceeds generic bound");cache.set(key,r);return r}
const U=14,V=7,depth=4,leaves=[];
for(let u=1;u<U;u++)for(let v=0;v<V;v++){
let p=2**u*5**v-1;if(p%3===1&&prime(p))leaves.push(p)
}
leaves.sort((a,b)=>a-b);
if(new Set(leaves).size!==leaves.length)throw Error("duplicate leaves");
// Omitted leaf budgets B(q)=1+2/(2^u5^v-2).
// For 2^u5^v>=4: increment <=4/(2^u5^v).
// Union bound over u>=U OR v>=V, sum geometric series.
const S=add(Q(5,2n**BigInt(U-1)),Q(1,5n**BigInt(V-1)));
const tail=div(Q(1),sub(Q(1),S));
const generic=mul(tail,prod(leaves.map(B)));
const refined=mul(tail,prod(leaves.map(q=>path(q,depth))));
const five=add(Q(1),Q(1,5n**41n));
const absent3large=prod([generic,Q(9,8),five]);
const absent3small=prod([Q(5,4),Q(8,7),Q(12,11),five]); // <=2 support primes, all >=7
const oddSmall=prod([Q(5,4),Q(4,3),Q(8,7),five]); // a=2, <=2 support primes
const oddAll=mul(Q(4,3),refined);
if(!lt(generic,Q(7,4))||!lt(absent3large,Q(2))||!lt(absent3small,Q(2))||!lt(oddSmall,Q(2)))throw Error("global bounds failed");
const forced=[7,19,31,79].map(q=>{
 if(!leaves.includes(q))throw Error("missing enumerated leaf");
 const bound=prod([div(oddAll,path(q,depth)),Q(65,64),five]);
 if(!lt(bound,Q(2)))throw Error("not forced "+q);
 return {q,upper_truncated:dec(bound),strict_below_two:true};
});
console.log(JSON.stringify({U,V,depth,leaves,tail_increment_sum:S.map(String),generic_no_three_upper_truncated:dec(generic),refined_no_three_upper_truncated:dec(refined),absent3_a_ge3_upper_truncated:dec(absent3large),absent3_a2_upper_truncated:dec(absent3small),odd_a2_upper_truncated:dec(oddSmall),odd_e_support_upper_truncated:dec(oddAll),forced,prime_tests:primeCache.size,all_assertions_passed:true},null,2));
