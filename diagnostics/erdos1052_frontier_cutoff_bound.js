// Conditional on the prior odd-e 1951 branch's 33 mandatory primes.
// Exact independent SPF + BigInt rational path bound; run node FILE [N].
function audit(N=5000000){
  const P0=new Set([3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191]);
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
  const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),lt=(x,y)=>x[0]*y[1]<y[0]*x[1],prod=xs=>xs.reduce(mul,Q(1)),f=p=>Q(p+1,p),max=(x,y)=>lt(x,y)?y:x;
  const dec=x=>{const s=10n**15n,k=(x[0]*s+x[1]-1n)/x[1];return `${k/s}.${String(k%s).padStart(15,"0")}`};
  const assert=(x,m)=>{if(!x)throw Error(m)};
  assert(N>=8192&&N<=50000000&&Number.isSafeInteger(N),"bad limit");
  const spf=new Uint32Array(N+2);for(let i=2;i<spf.length;i++)spf[i]=i;
  for(let p=2;p*p<=N+1;p++)if(spf[p]===p)for(let i=p*p;i<=N+1;i+=p)if(spf[i]===i)spf[i]=p;
  function factor(n){const f=new Map();while(n>1){const p=spf[n];f.set(p,(f.get(p)||0)+1);n/=p}return f}
  const owned=new Set([3]);for(const p of P0){assert(spf[p]===p,"nonprime forced");for(const [q,k] of factor(p+1)){if(q===2||q===5)continue;assert(k===1&&P0.has(q)&&!owned.has(q),"bad forced closure");owned.add(q)}}
  const frontier=new Set([...P0].filter(p=>!owned.has(p)));
  const base=prod([...P0].map(f)), min=div(base,Q(2n*base[1]-base[0],base[1]));
  const nodes=new Map(), children=new Map(), leaves=[];let rejected=0;
  for(let p=7;p<=N;p+=6){if(spf[p]!==p||P0.has(p)||!lt(min,Q(p)))continue;
    const ff=factor(p+1),cs=[...ff.keys()].filter(q=>q!==2&&q!==5).sort((a,b)=>a-b);
    if(cs.some(q=>ff.get(q)!==1||owned.has(q)||(!frontier.has(q)&&!nodes.has(q)))){rejected++;continue}
    const ex=new Set([p]),cl=new Set(cs);let ok=true;
    for(const q of cs){if(frontier.has(q))continue;const z=nodes.get(q);if([...z.cl].some(r=>cl.has(r))||[...z.ex].some(r=>ex.has(r))){ok=false;break}for(const r of z.cl)cl.add(r);for(const r of z.ex)ex.add(r)}
    if(!ok||!lt(mul(base,prod([...ex].map(f))),Q(2))){rejected++;continue}
    nodes.set(p,{ex,cl});if(cs.length){const q=cs[0];if(!children.has(q))children.set(q,[]);children.get(q).push(p)}else leaves.push(p);
  }
  let power5=1,rec=Q(0);
  while(2*power5<=N+1){let power2=2;while(power2*power5<=N+1)power2*=2;rec=add(rec,Q(2,power2*power5));power5*=5}
  rec=add(rec,Q(5,4*power5));const S=mul(Q(2*(N+2),N),rec);assert(lt(S,Q(1)),"tail");
  const tail=Q(S[1],S[1]-S[0]),powers=mul(Q(2n**98n+1n,2n**98n),Q(5n**41n+1n,5n**41n));
  function bound(forbidden){
    const alive=new Set([...nodes].filter(([p,z])=>![...z.ex].some(r=>forbidden.has(r))).map(([p])=>p));
    const dp=new Map();for(const q of [...alive,...frontier].sort((a,b)=>b-a)){const low=Math.max(N+1,2*q-1);let b=Q(low+1,low-1);for(const p of children.get(q)||[])if(alive.has(p))b=max(b,mul(f(p),dp.get(p)));dp.set(q,b)}
    return mul(mul(mul(base,prod([...frontier].map(q=>dp.get(q)))),prod(leaves.filter(q=>alive.has(q)).map(q=>mul(f(q),dp.get(q))))),mul(tail,powers));
  }
  const full=bound(new Set()),small=[...nodes.keys()].filter(p=>p<=100000);
  const singles=[],pairs=[];for(let i=0;i<small.length;i++){const p=small[i],x=bound(new Set([p]));if(lt(x,Q(2)))singles.push([p,dec(x)]);for(let j=i+1;j<small.length;j++){const q=small[j],z=bound(new Set([p,q]));if(lt(z,Q(2)))pairs.push([p,q,dec(z)])}}
  if(N===5000000){assert(nodes.size===138&&rejected===173925&&pairs.length===17,"independent Python comparison");assert(dec(full)==="2.000235006802127","independent upper comparison")}
  return {N,mandatory_count:P0.size,frontier:[...frontier].sort((a,b)=>a-b),admissible_extra_primes:nodes.size,rejected,extra_leaves:leaves,tail_sum_upper:dec(S),full_upper:dec(full),full_strictly_below_two:lt(full,Q(2)),single_absence_certificates:singles,pair_absence_certificates:pairs,small_candidates:small};
}
console.log(JSON.stringify(audit(Number(process.argv[2]||5000000)),null,2));
