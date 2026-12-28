/* Run with node tests/model.cjs. The tests exercise the implementation only. */
const assert = require('node:assert/strict');
const {R,mu,cap,unit,orbit,cases,experiment,csv}=require('../model.js');
function near(x,y,eps) { assert(Math.abs(x-y)<eps, x+' != '+y); }
const main=experiment(cases.optimum);
assert(main.bound>539.346101650 && main.bound<539.346101651);
assert.equal(main.first,main.last);
assert.equal(main.bound,main.smaller);
const strict=experiment(cases.rounding);
assert(strict.axis<cap && strict.first>539.346 && strict.last>539.346);
assert(strict.smaller<main.bound);
assert.equal(strict.bound,main.bound);
assert.equal(experiment(cases.shifted).closest,18);
near(experiment(cases.shifted).smaller,323.6577655,5.1e-8);
near(experiment(cases.circle).smaller,474.4801902,5.1e-8);
near(experiment(cases.circle).at(0).radius,R,1e-9);
for(const patch of [{gap:0},{gap:65},{axis:9001},{axis:6300},{phase:-.01},{phase:1.1},{miss:-1},{miss:64}]){
  assert.throws(()=>experiment({...cases.optimum,...patch}),RangeError);
}
// Independent reference in normalized units, using monotone bisection.
function reference(axis,miss,t) {
  const alpha=R/axis, M=Math.abs(t)/unit*alpha**1.5;
  let lo=0,hi=1;
  for(let i=0;i<64;i++){
    const E=(lo+hi)/2;
    if(E-(1-alpha)*Math.sin(E)<M)lo=E;else hi=E;
  }
  const z=(lo+hi)/2, X=(Math.cos(z)-(1-alpha))/alpha;
  const Y=Math.sqrt((2-alpha)/alpha)*Math.sin(z);
  return Math.sqrt((miss*X)**2+4*R**2*Y**2);
}
let n=0;
for(const axis of [6371,6500,7000,8000,8999.9999,9000])
for(const gap of [1,15,42,60,64])
for(const miss of [0,0.1,1.5,10,63.7])
for(const phase of [0,.12,.3,.49,.5,.51,.8,1]){
  const conf={axis,gap,miss,phase},e=experiment(conf);
  const mirror=experiment({...conf,phase:1-phase});
  near(e.first,mirror.last,1e-9);
  near(e.at(e.closest).range,miss,1e-10);
  near(e.bound,reference(cap,miss,gap/2),1e-9);
  assert(e.smaller<=e.bound+1e-9);
  for(const time of [0,gap*.1,e.closest,gap/2,gap]) {
    const r=e.at(time);
    near(r.range,reference(axis,miss,time-e.closest),1e-9);
    near(Math.hypot(...r.posA.map((x,i)=>x-r.posB[i])),r.range,1e-9);
    assert(r.range>=miss-1e-9 && r.radius>=R-1e-9);
    for(const body of ['A','B']){
      const x=r['pos'+body],v=r['vel'+body],dt=.01;
      near(Math.hypot(...x),r.radius,1e-9);
      near(Math.hypot(...v)**2,mu*(2/r.radius-1/axis),1e-10);
      const p=e.at(time+dt),m=e.at(time-dt);
      for(let j=0;j<3;j++){
        near((p['pos'+body][j]-m['pos'+body][j])/(2*dt),v[j],5e-9);
        near((p['vel'+body][j]-m['vel'+body][j])/(2*dt),-mu*x[j]/r.radius**3,2e-11);
      }
    }
    n++;
  }
}
const rows=csv(strict).trim().split(/\r?\n/).slice(1).map(s=>s.split(',').map(Number));
assert.equal(rows.length,201);
assert(rows.every(row=>row.length===13 && row.every(Number.isFinite)));
near(rows[100][7],1.5,1e-12);
assert.equal(rows[0][7],strict.first);
assert.equal(rows.at(-1)[7],strict.last);
console.log('PASS',n,'state checks across',n/5,'configurations, plus presets, domain and CSV tests.');
