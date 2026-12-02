#!/usr/bin/env node
// Exact integer regression; no extrapolation to H2.
function audit(){
  const assert=(c)=>{if(!c)throw Error("certificate failed")};
  const pow=(a,n,m)=>{let v=1n;a%=m;while(n>0n){if(n%2n)v=v*a%m;a=a*a%m;n/=2n}return v};
  const factors=n=>{let a=[];for(let d=2n;d*d<=n;d=d===2n?3n:d+2n){while(n%d===0n){a.push(d);n/=d}}if(n>1n)a.push(n);return a};
  const prime=p=>p>1n&&factors(p).length===1;
  const ord=(a,p)=>{let n=p-1n;for(const q of new Set(factors(n)))while(n%q===0n&&pow(a,n/q,p)===1n)n/=q;assert(pow(a,n,p)===1n);return n};
  const sh=p=>{let d=p+1n,h=0,t=0;while(d%2n===0n){d/=2n;h++}while(d%5n===0n){d/=5n;t++}return [h,t,d]};
  const prod=a=>a.reduce((x,y)=>x*y,1n);
  const abs=x=>x<0n?-x:x;
  const pp=(n)=>2n**BigInt(n);
  const gap=(N,m,L,mu)=>{
    let U=prod(L.map(([h,t])=>pp(h)*5n**BigInt(t))),V=prod(L.map(([h,t])=>pp(h)*5n**BigInt(t)-1n));
    let z=mu===null?1n:5n**BigInt(mu),en=mu===null?0n:1n;
    assert(2n*V>U && (U-V)*z<=U*en);
    let c=pp(N)+1n,d=pp(N-m)*(pp(m)+1n);
    assert(abs(c*U-d*V)*pp(m)*z<=2n*d*V*(z+en*pp(m)));
    assert((c*U-pp(N)*V)*pp(N)*z<=2n*pp(N)*V*(z+en*pp(N)));
  };
  let packets=0, rejected=0, roots=0,leafShapes=0,mixed=[],lift=0,gaps=0;
  for(const b of [1,2,4,8,16])for(const q of [3,5,7,11,13,17,19,23,29,31])for(let Q=q;b*Q<=36;Q*=q){
    let N=b*Q,m=N/q,G=(pp(N)+1n)/(pp(m)+1n),f=factors(G),ps=f.filter(p=>p!==5n);
    if(new Set(ps).size!==ps.length||ps.some(p=>pow(2n,BigInt(m),p)===p-1n)){rejected++;continue}
    let B=5n**BigInt(f.filter(p=>p===5n).length),L=[];
    for(const p of ps){assert(ord(2n,p)===BigInt(2*N));roots++;let [h,t,d]=sh(p);assert(h>=1&&h<=(b===1?2:1));if(d===1n){assert(t>=1);L.push([h,t])}else B*=p}
    assert(B*prod(L.map(([h,t])=>pp(h)*5n**BigInt(t)-1n))===G);
    let mu=null;if(q===5){assert(L.length===0)}else{for(let t=1;t<=Q;t++)if((pow(5n,BigInt(t),BigInt(Q))-1n)%BigInt(Q)===0n||(b===1&&(2n*pow(5n,BigInt(t),BigInt(Q))-1n)%BigInt(Q)===0n)){mu=t;break}assert(mu!==null&&L.every(([h,t])=>t>=mu))}
    gap(N,m,L,mu);packets++;
  }
  for(let h=1;h<=6;h++)for(let t=1;t<=10;t++){
    let p=pp(h)*5n**BigInt(t)-1n;leafShapes++;if(!prime(p))continue;
    let o=ord(5n,p);if(o%2n!==0n)continue;let e=o/2n;
    assert(h===1&&t%2===0&&pow(5n,e,p)===p-1n&&pow(2n,e,p)===1n);mixed.push([String(p),t,String(e)]);
  }
  let five=0;for(let e=1;e<=16;e++){let S=5n**BigInt(e)+1n,ps=[...new Set(factors(S))].filter(p=>p!==2n);let M=prod(ps.filter(p=>{let [h,t,d]=sh(p);return d===1n&&t>0}));assert(S%M===0n&&(pp(e)-1n)%M===0n);if(e%2===0)assert(ps.every(p=>{let [h,t,d]=sh(p);return d!==1n||t!==0}));five++}
  for(let q=3n;q<150n;q+=2n){if(q===5n||!prime(q))continue;let r=ord(5n,q),v=1;while(pow(5n,r,q**BigInt(v+1))===1n)v++;for(let j=1;j<=6;j++){let Q=q**BigInt(j),o=r*q**BigInt(Math.max(0,j-v));assert(pow(5n,o,Q)===1n);for(const l of new Set([...factors(r),...(o%q===0n?[q]:[])]))assert(pow(5n,o/l,Q)!==1n);if(v===1&&j>=2)assert(o*o>=Q);lift++}}
  for(let m=1;m<=8;m++)for(let N=m+1;N<=m+10;N++)for(let t=1;t<=6;t++)for(let mask=0;mask<64;mask++){
    let L=[];for(let i=0;i<6;i++)if(mask&(1<<i))L.push([1+i%2,t+Math.floor(i/2)]);gap(N,m,L,t);gaps++;
  }
  let caps=[];for(const [k,c,A,j] of [[32,7,318,5],[21,3,194,3]]){let a=BigInt(A),K=BigInt(k);assert((a-1n)**K*pp(42*j)<=5n**BigInt(41*j));assert(pp(A-c)>a**K);assert(2n*a**K>(a+1n)**K);caps.push({degree:k,shift:c,minimum_a:A,five_core_power:j})}
  return {status:"THIRD_EXACT_ROOT_CORE_AUDIT_ACCEPTED",packets,rejected,roots,leafShapes,mixed,five,lift,gaps,caps};
}
console.log(JSON.stringify(audit(),null,2));
