// Exact arithmetic certificate, conditional on previously derived 16-prime support; node, no dependencies.
function audit(){
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function Q(a,b=1){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]}
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],max=(a,b)=>lt(a,b)?b:a;
  const prod=xs=>xs.reduce(mul,Q(1)), B=q=>Q(q+1,q-1),f=q=>Q(q+1,q);
  const dec=x=>{const t=x[0]*10n**12n/x[1];return `${t/10n**12n}.${String(t%10n**12n).padStart(12,'0')}`};
  const cache=new Map(),fc=new Map();
  function prime(n){if(cache.has(n))return cache.get(n);if(!Number.isSafeInteger(n))throw Error("unsafe integer");let b=n>=2;for(let d=2;b&&d*d<=n;d++)if(n%d===0)b=false;cache.set(n,b);return b}
  function factor(n){if(fc.has(n))return fc.get(n);const orig=n,rs=[];for(let d=2;d*d<=n;d++)if(n%d===0){let k=0;while(n%d===0){n/=d;k++}rs.push([d,k])}if(n>1)rs.push([n,1]);fc.set(orig,rs);return rs}
  const ordinary=n=>factor(n).filter(([q])=>q!==2&&q!==5);
  const U=18,V=9,K=160,D=7,C=1000000;
  const leaves=[];for(let u=1;u<U;u++)for(let v=0;v<V;v++){const q=2**u*5**v-1;if(q%3===1&&prime(q))leaves.push(q)}
  leaves.sort((a,b)=>a-b);
  const inc=add(Q(5,2n**BigInt(U-1)),Q(1,5n**BigInt(V-1))),tail=Q(inc[1],inc[1]-inc[0]);
  const base=[3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499];
  const fullFactor=mul(add(Q(1),Q(1,2n**38n)),add(Q(1),Q(1,5n**41n)));
  let calls=0,nodes=0;
  function bound(S,X){
    calls++;const s=new Set(S),x=new Set(X),owner=new Map(),smallest=new Map(),memo=new Map();
    for(const p of s){
      if(x.has(p)||!prime(p)||(p!==3&&p%3!==1))throw Error("invalid forced set");
      const ch=ordinary(p+1);
      for(const [q,k] of ch){if(k!==1||!s.has(q)||owner.has(q))throw Error("not closed or collision");owner.set(q,p)}
      if(ch.length)smallest.set(p,ch[0][0]);
    }
    function path(q,d){
      if(x.has(q))return Q(1);
      const key=`${q}:${d}`;if(memo.has(key))return memo.get(key);
      let result;
      if(owner.has(q)){
        const p=owner.get(q);
        result=smallest.get(p)===q?mul(f(q),path(p,d)):f(q);
      }else if(d===0||q>C) result=B(q);
      else{
        let best=B(K*q-1);
        for(let k=2;k<K;k+=6){
          const p=k*q-1;
          if(x.has(p)||k%q===0)continue;
          if([...owner].some(([r,t])=>(p+1)%r===0&&p!==t))continue;
          if(ordinary(k).some(([r,j])=>r<=q||r%3!==1||j!==1||x.has(r)))continue;
          if(prime(p))best=max(best,path(p,d-1));
        }
        result=mul(f(q),best);
      }
      if(lt(B(q),result))throw Error("invalid path majorant");
      memo.set(key,result);return result;
    }
    const z=prod([Q(4,3),tail,...leaves.map(q=>path(q,D))]);
    nodes+=memo.size;return z;
  }
  const global=bound(base,[]);
  const exclusions=[[487,1951],[487,997],[487,1279],[997,1279]];
  const pairs=exclusions.map(X=>{const z=mul(bound(base,X),fullFactor);if(!lt(z,Q(2)))throw Error("failed pair "+X);return {absent:X,upper_truncated:dec(z),exact_below_two:true}});
  if(!prime(487)||!prime(1951)||488%61||1952%61)throw Error("bad collision");
  const mandatoryIf1951=[823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191];
  const conditional=mandatoryIf1951.map(p=>{
    const z=mul(bound([...base,1951],[p]),fullFactor);if(!lt(z,Q(2)))throw Error("failed conditional "+p);
    return {absent:p,upper_truncated:dec(z),exact_below_two:true};
  });
  const S=[...base,1951,...mandatoryIf1951].sort((a,b)=>a-b);
  const lower=prod(S.map(f)),upper=mul(bound(S,[]),fullFactor);
  const val=(p,b)=>factor(p+1).find(([q])=>q===b)?.[1]||0;
  const weight2=S.reduce((a,p)=>a+val(p,2),0),weight5=S.reduce((a,p)=>a+val(p,5),0);
  if(weight2!==98||weight5!==22)throw Error("weight mismatch");
  const r={parameters:{U,V,K,D,C},leaves,tail_increment:inc.map(String),global_support_upper_truncated:dec(global),pairs,conditional_if_1951:conditional,conditional_support:S,conditional_v2_weight:weight2,conditional_v5_weight:weight5,conditional_support_lower_truncated:dec(lower),conditional_full_upper_truncated:dec(upper),conditional_branch_still_open:lt(lower,Q(2))&&!lt(upper,Q(2)),bound_calls:calls,path_nodes:nodes,exact_prime_tests:cache.size,all_assertions_passed:true};return r;
}
console.log(JSON.stringify(audit(),null,2));
