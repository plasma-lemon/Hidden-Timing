// Run with Node.js 18+ or compatible JavaScript. No imports or I/O beyond console.
// v = squared coefficient of variation, N = number of phases, n = N - 1.
// Use n=Infinity for no phase cap. Input domain 1/(n+1)<v<1.
"use strict";
function minimum(vs,ns,umin=0) {
  const ys=vs.map(v=>(1-v)/(1+v)), at=Math.atanh;
  let a=Math.max(umin,...ys.map((y,i)=>y/ns[i]+Math.sqrt(y+(y/ns[i])**2)));
  if(!(a<1) || vs.some((v,i)=>v<=1/(ns[i]+1)||v>=1)) throw Error("outside domain");
  function f(u,deriv) {
    let val=deriv?4*(at(u)+u/(1-u*u)):4*u*at(u);
    for(let i=0;i<ys.length;i++) {
      const y=ys[i],n=ns[i],d=u*u-y;
      if(n===Infinity){val+=deriv?-8*u*y*y/(d*d):4*u*u*y/d;continue;}
      const t=2*u*y/(n*d);
      val+=deriv?2*n*(at(t)-t*(u*u+y)/d/(1-t*t)):2*n*u*at(t);
    }
    return val;
  }
  let b=1;
  for(let k=0;k<65;k++){let u=(a+b)/2;if(u===a||u===b)break;
    if(f(u,true)<0)a=u;else b=u;
  }
  let u=(a+b)/2;
  return {u,cost:f(u,false)};
}
function check(x,s="test failed"){if(!x)throw Error(s)}
const sum=a=>a.reduce((s,t)=>s+t,0);
const vec=(n,f=()=>0)=>Array.from({length:n},(_,i)=>f(i));
const matrix=n=>vec(n,()=>vec(n));
const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
function solve(A,b) { // direct elimination with partial pivoting
  const m=A.map((r,i)=>[...r,b[i]]), n=m.length;
  for(let i=0;i<n;i++) {
    let j=i;
    for(let k=i+1;k<n;k++)if(Math.abs(m[k][i])>Math.abs(m[j][i]))j=k;
    [m[i],m[j]]=[m[j],m[i]];
    const p=m[i][i];check(Math.abs(p)>1e-15,"pivot");
    for(let k=i;k<=n;k++)m[i][k]/=p;
    for(let k=0;k<n;k++)if(k!==i) {
      const c=m[k][i]; for(let l=i;l<=n;l++)m[k][l]-=c*m[i][l];
    }
  }
  return m.map(r=>r[n]);
}
function observe(Q,k) { // receives only off-diagonal rates and a cut; recovers pi
  const N=Q.length, ids=vec(N,i=>i), blocks=[ids.slice(0,k),ids.slice(k)];
  const L=Q.map((r,i)=>r.map((a,j)=>i===j?sum(r):-a));
  const A=ids.map(i=>L.map(r=>r[i]));A[0]=ids.map(()=>1);
  const pi=solve(A,ids.map(i=>+(i===0)));
  check(Math.min(...pi)>0);
  const F=Q.map((r,i)=>r.map(t=>t*pi[i]));
  let sigma=0,H=0,x=0,rate=0;
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++) {
    let a=F[i][j],b=F[j][i]; if(a+b===0)continue;
    sigma+=(a-b)*Math.log(a/b);
    if(i<k&&j>=k){rate+=a;H+=Math.sqrt(a*b);x+=(a-b)**2/(a+b);}
  }
  let usq=1-(H/rate)**2, rms=x/(2*rate);
  const obs=blocks.map((B,c)=>{
    const alpha=B.map(i=>sum(blocks[1-c].map(j=>F[j][i]))/rate);
    const M=B.map(i=>B.map(j=>L[i][j]));
    const h=solve(M,B.map(()=>1)), h2=solve(M,h.map(t=>2*t)), t=dot(alpha,h);
    const v=dot(alpha,h2)/t**2-1;
    const f0=dot(alpha,M.map(sum));
    return {t,v,f0};
  });
  return {cost:sigma/rate,usq,rms,obs};
}
function ring(vs,ns,u,means=[1,1]) { // reset state if only one variance specified
  const N=ns[0]+1+(ns[1]||0)+1, F=matrix(N), weights=[];
  let start=0;
  for(let i=0;i<2;i++) {
    let n=ns[i]||0,v=vs[i],y=(1-v)/(1+v);
    for(let j=0;j<=n;j++){
      let k=start+j,l=(k+1)%N;
      weights.push(means[i]*(n===0?1:j===0||j===n?(v+(1-v)/n)/2:(1-v)/n));
      let w=j===n?0.5:n*(u*u/y-1)/4;
      F[k][l]=w+u/2; F[l][k]=w-u/2;
      check(F[l][k]>0);
    }
    start+=n+1;
  }
  return F.map((r,i)=>r.map(t=>t/weights[i]));
}
function run(){
  let seed=190627;
  const rnd=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/4294967296);
  const integer=n=>Math.floor(n*rnd());
  let maxError=0,witnesses=0;
  function eq(a,b){let e=Math.abs(a-b)/(1+Math.abs(b));maxError=Math.max(maxError,e);check(e<2e-8,"mismatch "+a+" vs "+b)}
  for(let i=0;i<500;i++) {
    const ns=vec(1+i%2,()=>1+integer(14));
    const vs=ns.map(n=>1/(n+1)+n/(n+1)*(.02+.96*rnd()));
    const {u,cost}=minimum(vs,ns), means=[.2+3*rnd(),.2+3*rnd()];
    const O=observe(ring(vs,ns,u,means),ns[0]+1);
    eq(O.cost,cost);eq(O.usq,u*u);
    O.obs.forEach(({v,t},j)=>{eq(t,means[j]);eq(v,vs[j]??1);});
    witnesses++;
  }
  let counts=[],smallest=Infinity,rejectedShortcut=0;
  for(let mode=0;mode<4;mode++){
    let active=0,both=0;
    for(let trial=0;trial<3000;trial++){
      let k=2+integer(5),N=k+2+integer(5);
      const Q=matrix(N);
      for(let i=0;i<N;i++) {
        let j=(i+1)%N;
        Q[i][j]=Math.exp((rnd()-.5)*(mode===0?5:2));
        Q[j][i]=Q[i][j]*Math.exp(mode===0?(rnd()-.5)*6:-.4-4*rnd());
      }
      for(let i=0;i<N;i++)for(let j=i+2;j<N;j++){
        if(Q[i][j]||rnd()>[.6,.15,.5,.8][mode])continue;
        const a=mode<2?1:mode===2?.05:.002;
        Q[i][j]=a*Math.exp(4*rnd()-2);Q[j][i]=a*Math.exp(4*rnd()-2);
      }
      let o=observe(Q,k),vs=[],ns=[];
      o.obs.forEach(({t,v,f0},i)=>{
        if(o.rms<1-t*f0-1e-8)rejectedShortcut++;
        check(o.usq>=1-t*f0-1e-8,"short time");
        if(v<1-1e-7){vs.push(v);ns.push((i?N-k:k)-1)}
      });
      if(!vs.length)continue;
      active++;if(vs.length===2)both++;
      const {cost}=minimum(vs,ns,Math.sqrt(Math.max(0,...o.obs.map(b=>1-b.t*b.f0))));
      let delta=o.cost-cost;
      smallest=Math.min(delta,smallest);check(delta>=-1e-7,"counterexample "+delta);
    }
    counts.push({mode,trials:3000,active,both});
  }
  const eqQ=[[0,2,1,3],[2,0,3,4],[1,3,0,5],[3,4,5,0]];
  const e=observe(eqQ,2);eq(e.cost,0);check(e.obs.every(b=>b.v>=1-1e-12));
  for(let q of [.05,.25,.5,.8,.97]){
    let O=observe([[0,1,q],[q,0,1],[1,q,0]],2);
    const d=(1-q)/(1+q),v=(3-d*d)/(3+d*d);
    eq(O.obs[0].v,v);eq(O.usq,d*d);eq(O.obs[0].f0,2*q/(1+q));
    eq(O.cost,minimum([v],[1],d).cost);
    eq(O.cost*(1+q)/3,(1-q)*Math.log(1/q));
  }
  return {witnesses,maxError,counts,smallest,rejectedShortcut,control:e,example:minimum([.5,.4],[3,5])};
}
function sensor(f,eta=.5,g=1){
let S=2*g+f, mu=(g*f+f*f*(1-eta*eta)/2)/S,s2=f*f*(1-eta*eta)/4,d=Math.sqrt(mu*mu-s2),L=2*d*Math.atanh(d/mu),B=L+4*d*d/(S-2*mu),U=L+2*d*Math.atanh(2*d/(S-2*mu)),y=d*d/(mu*(S-mu)),v=(1-y)/(1+y);
return {f,S,mu,d,L,B,U,v,closed:(B-L)/(U-L),slope:U/(2*g/Math.sqrt(1-eta*eta)-f)} }
// Second generator: superpose directed cycles with independently chosen traffic.
// We know stationary masses and flows before solving for the stationary distribution.
function holdout() {
  let seed=422975;
  const rnd=()=>{seed=(seed*48271)%2147483647;return seed/2147483647};
  const pick=n=>Math.floor(rnd()*n);
  let tests=0,active=0,both=0,smallest=Infinity,knownError=0;
  for(let it=0;it<10000;it++) {
    const k=2+pick(7), N=k+2+pick(7), F=matrix(N);
    const p=vec(N,()=>Math.exp(1.6*rnd()));
    function cycle(ids,a,b){
      ids.forEach((i,t)=>{
        const j=ids[(t+1)%ids.length];F[i][j]+=a;F[j][i]+=b;
      });
    }
    cycle(vec(N,i=>i),1,.005+.4*rnd());
    const count=1+pick(7);
    for(let c=0;c<count;c++){
      const B=vec(N,i=>i),len=2+pick(N-1);
      for(let i=N-1;i>0;i--){let j=pick(i+1);[B[j],B[i]]=[B[i],B[j]]}
      const a=Math.exp(8*rnd()-7);
      cycle(B.slice(0,len),a,a*(.01+rnd()));
    }
    const Q=F.map((r,i)=>r.map(x=>x/p[i]));
    const o=observe(Q,k);
    let E=0,R=0;
    for(let i=0;i<N;i++)for(let j=i+1;j<N;j++) {
      if(!F[i][j])continue;
      E+=(F[i][j]-F[j][i])*Math.log(F[i][j]/F[j][i]);
      if(i<k&&j>=k)R+=F[i][j];
    }
    knownError=Math.max(knownError,Math.abs(E/R-o.cost)/(1+o.cost));
    check(knownError<1e-9);tests++;
    let vs=[],ns=[];
    o.obs.forEach(({v,t,f0},i)=>{
      check(1-t*f0<=o.usq+1e-8);
      if(v<1-1e-7){vs.push(v);ns.push((i?N-k:k)-1)}
    });
    if(!vs.length)continue;
    active++;if(vs.length===2)both++;
    const lower=Math.sqrt(Math.max(0,...o.obs.map(b=>1-b.t*b.f0)));
    const delta=E/R-minimum(vs,ns,lower).cost;
    smallest=Math.min(smallest,delta);check(delta>=-1e-7);
  }
  return {tests,active,both,smallest,knownError};
}
function applications() {
  const sensors=[];
  for(let f of [1,2,2.3]){
    const a=sensor(f), {S,mu,d,v,L,B,U}=a;
    const b=minimum([v,v],[Infinity,Infinity],d/mu).cost*mu/2;
    const c=minimum([v,v],[1,1],d/mu).cost*mu/2;
    check(Math.abs(b-B)+Math.abs(c-U)<1e-10);
    // Recompute the statistics from the four-state generators, with no fitted parameters.
    for(let optimized of [false,true]) {
      const h=S/2;
      const [r,s,p,q]=optimized?[h-mu+d,h-mu-d,mu-d,mu+d]:[1,1,f/4,3*f/4];
      const o=observe([[0,r,0,p],[s,0,q,0],[0,p,0,r],[q,0,s,0]],2);
      for(let z of o.obs){
        check(Math.abs(z.v-v)+Math.abs(1/z.t-mu)+Math.abs(1-z.t*z.f0-(d/mu)**2)<1e-10);
      }
      check(Math.abs(o.cost*mu/2-(optimized?U:f/S*Math.atanh(.5)))<1e-10);
    }
    sensors.push(a);
  }
  return {sensors,renewal:minimum([481/842],[Infinity],19/21).cost*7/20};
}
// Positive-series enclosures in units of 1e-20. Each floor loses <1 unit.
function certified(){
  const scale=10n**20n;
  function series(a,b,p,q,terms) {
    let lo=0n,z=a*scale,r=b;
    for(let k=0n;k<terms;k++){
      lo+=z/(r*(2n*k+1n));z*=p;r*=q;
    }
    return [lo,lo+terms+1n+z*q/(r*(2n*terms+1n)*(q-p))];
  }
  const add=(x,y)=>x.map((t,i)=>t+y[i]);
  const L=series(13n,132n,13n,121n,32n);
  const B=add(L,series(13n,300n,0n,1n,1n));
  const U=add(L,series(13n,300n,13n,625n,32n));
  const R=add(series(361n,315n,361n,441n,250n),series(361n,630n,0n,1n,1n));
  check(B[0]>14559159n*10n**12n && U[1]<14589585n*10n**12n);
  check(1000n*(B[0]-L[1])>993n*(U[1]-L[0]));
  check(R[0]>247031297n*10n**12n);
  return [L,B,U,R].map(pair=>pair.map(String));
}
console.log(JSON.stringify([run(),holdout(),applications(),certified()],null,2));