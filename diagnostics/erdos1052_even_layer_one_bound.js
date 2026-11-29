// Universal abundance bound for e=2 mod 4. Standard Node, exact BigInt rationals.
function audit(){
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]};
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],max=(a,b)=>lt(a,b)?b:a;
  const B=q=>Q(q+1,q-1),f=q=>Q(q+1,q),dec=x=>{const t=x[0]*10n**12n/x[1];return String(t/10n**12n)+"."+String(t%10n**12n).padStart(12,"0")};
  const pc=new Map(),fc=new Map();
  function prime(n){if(pc.has(n))return pc.get(n);if(!Number.isSafeInteger(n))throw Error("unsafe");let yes=n>=2;if(n>2&&n%2===0)yes=false;for(let d=3;yes&&d*d<=n;d+=2)if(n%d===0)yes=false;pc.set(n,yes);return yes}
  function ordinary(n){if(fc.has(n))return fc.get(n);const orig=n;for(const q of [2,5])while(n%q===0)n/=q;const out=[];for(let d=3;d*d<=n;d+=2){let j=0;while(n%d===0){n/=d;j++}if(j)out.push([d,j])}if(n>1)out.push([n,1]);fc.set(orig,out);return out}
  const U=18,V=9,K=160,D=7,C=1000000,leaves=[];
  for(let u=1;u<U;u++)for(let v=0;v<V;v++){const q=2**u*5**v-1;if(q%3===1&&prime(q))leaves.push(q)}
  leaves.sort((a,b)=>a-b);
  const inc=add(Q(5,2n**BigInt(U-1)),Q(1,5n**BigInt(V-1))),tail=Q(inc[1],inc[1]-inc[0]);
  let nodes=0;
  function bound(roots){
    const memo=new Map();
    function path(q,d){
      const key=q+":"+d;if(memo.has(key))return memo.get(key);
      let z;
      if(roots.some(r=>(q+1)%r===0))z=Q(1); // q cannot occur at all
      else if(roots.includes(q))z=f(q); // root already supplied by a source, no predecessor
      else if(d===0||q>C)z=B(q);
      else{
        let best=B(K*q-1);
        for(let k=2;k<K;k+=6){const p=k*q-1;
          if(roots.some(r=>(p+1)%r===0)||k%q===0)continue;
          if(ordinary(k).some(([r,j])=>r<=q||r%3!==1||j!==1))continue;
          if(prime(p))best=max(best,path(p,d-1));
        }z=mul(f(q),best);
      }
      if(lt(B(q),z))throw Error("bad majorant");memo.set(key,z);return z;
    }
    let z=mul(mul(mul(Q(4,3),tail),Q(2n**18n+1n,2n**18n)),Q(5n**41n+1n,5n**41n));
    for(const q of leaves)z=mul(z,path(q,D));
    nodes+=memo.size;return z;
  }
  const z=bound([13]),z313=bound([313]);
  const z221=mul(z,B(221));
  if(!lt(z,Q(2))||!lt(z221,Q(2)))throw Error("global threshold failed");
  const bad=[];
  for(let p=7;p<=220;p++){
    if(!prime(p)||p%3!==2||(p+1)%13===0||(p+1)%9===0)continue;
    if(ordinary(p+1).some(([r,j])=>j!==1||(r!==3&&r%3!==1)))continue;
    let m=1;while((2n**BigInt(4*m))%BigInt(p)!==1n){m+=2;if(m>p)throw Error("no odd m")}
    if(m>p||m%2!==1)throw Error("bad modular certificate");
    bad.push({p,odd_m:m,successor_factors:ordinary(p+1)});
  }
  if(bad.map(x=>x.p).join(",")!=="11,23,29,41,47,59,83,113,149,167,191")throw Error("bad list");
  const refined=bad.map(({p,successor_factors})=>{const roots=[13,...successor_factors.filter(([r])=>r!==3).map(([r])=>r)];const k=p===149?10:4;if(p===149&&prime(4*p-1))throw Error('unexpected prime');const v=mul(mul(bound(roots),f(p)),B(k*p-1));return {p,roots,min_multiplier:k,upper_truncated:dec(v),upper_exact:v.map(String),excluded:lt(v,Q(2))};});
  const remaining=refined.filter(x=>!x.excluded).map(x=>x.p);if(remaining.join(',')!=='11,23,29,47,59')throw Error('refined list');
  return {refined,remaining,parameters:{U,V,K,D,C},leaves,tail_increment:inc.map(String),root13_upper_truncated:dec(z),root13_upper_exact:z.map(String),root13_bad_ge_221_upper_truncated:dec(z221),root13_bad_ge_221_upper_exact:z221.map(String),root313_upper_truncated:dec(z313),root313_below_two:lt(z313,Q(2)),bad,prime_tests:pc.size,path_nodes:nodes,all_assertions_passed:true};
}
console.log(JSON.stringify(audit(),null,2));
