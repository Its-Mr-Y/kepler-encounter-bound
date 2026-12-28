(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const mint = '#75ecd1', amber = '#ffc282', dim = '#9cb6ce', white = '#f0f7ff';
  let data, time = 0, overview = false, playing = false, frame, previous = 0;
  const dec = (n,k=3) => n.toFixed(k);
  const controls = ['axis','miss','phase','gap'];
  const text = (id,value) => $(id).textContent = value;
  const pressed = (el,on) => el.setAttribute('aria-pressed',String(on));
  const progress = el => el.style.setProperty('--pct', 100*(el.value-el.min)/(el.max-el.min)+'%');
  function surface(id){
    const canvas=$(id), ctx=canvas.getContext('2d');
    const w=canvas.clientWidth,h=canvas.clientHeight,r=Math.min(window.devicePixelRatio || 1, 3);
    if(canvas.width!==Math.round(w*r) || canvas.height!==Math.round(h*r)){
      canvas.width=Math.round(w*r); canvas.height=Math.round(h*r);
    }
    ctx.setTransform(r,0,0,r,0,0);ctx.clearRect(0,0,w,h);
    function path(points,color,width=1,dash=[]){
      ctx.beginPath();points.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y));
      ctx.setLineDash(dash);ctx.strokeStyle=color;ctx.lineWidth=width;ctx.stroke();ctx.setLineDash([]);
    }
    function circle(x,y,r,color,fill=true,width=1){
      ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);
      if(fill){ctx.fillStyle=color;ctx.fill()}else{ctx.lineWidth=width;ctx.strokeStyle=color;ctx.stroke()}
    }
    function label(str,x,y,color=dim,align='left',size=11){
      ctx.font=size+'px Consolas, monospace';ctx.fillStyle=color;ctx.textAlign=align;
      ctx.textBaseline='middle';ctx.fillText(str,x,y);
    }
    return {w,h,ctx,path,label,circle};
  }
  function marker(g,p,color,dir,name){
    const [x,y]=p,{circle,path,label,ctx}=g;
    ctx.save();ctx.translate(x,y);ctx.rotate(dir);
    ctx.shadowColor=color;ctx.shadowBlur=14;
    circle(0,0,12,color+'26');circle(0,0,6,color);
    ctx.shadowBlur=0;path([[10,-4],[15,0],[10,4]],color,1.5);ctx.restore();
    label(name,x,y+(name==='A'?-22:23),color,'center',13);
  }
  function backdrop(g) {
    const {ctx,w,h,circle}=g;
    const grad=ctx.createRadialGradient(w*.48,h*.5,0,w*.5,h*.48,w*.57);
    grad.addColorStop(0,'#153552');grad.addColorStop(1,'#0b192900');
    ctx.fillStyle=grad;ctx.fillRect(0,0,w,h);
    for(let i=1;i<w/3;i++){
      const x=(Math.sin(i*317)+1)*7777%w,y=(Math.sin(i*417)+1)*7417%h;
      circle(x,y,i%7===0?.94:.55,i%4===0?'#94c5fd88':'#cce4ff44');
    }
  }
  function closeView(g,r,small=false) {
    const {ctx,w,h,path,label,circle}=g;
    const cx=w/2,cy=h*.455,angle=-.23,co=Math.cos(angle),si=Math.sin(angle);
    const maxY=Math.max(Math.abs(data.at(0).Y),Math.abs(data.at(data.gap).Y));
    const maxZ=data.miss/2;
    const scale=Math.min((w/2-30)/(co*maxY-si*maxZ), (cy-33)/(-si*maxY+co*maxZ));
    const xy=([,a,b])=>[cx+scale*(co*a+si*b),cy+scale*(si*a-co*b)];
    const step=10**Math.floor(Math.log10(.18*w/scale));
    const grid=step*scale*(step*scale<w*.04?5:step*scale<w*.08?2:1);
    ctx.save();ctx.translate(cx,cy);ctx.rotate(angle);
    for(let x=-Math.ceil(w/grid);x<=Math.ceil(w/grid);x++){
      path([[x*grid,-w],[x*grid,w]],x?'#91bcdd12':'#91bcdd35');
      path([[-w,x*grid],[w,x*grid]],x?'#91bcdd12':'#91bcdd35');
    }
    ctx.restore();
    if(!small){
      const len=grid;
      path([[20,20],[20,24],[20+len,24],[20+len,20]],dim);
      label(Number((len/scale).toPrecision(3))+' km',20+len/2,12,dim,'center',10);
    }
    const samples=Array.from({length:101},(_,i)=>data.at(i*data.gap/100));
    for(const [name,color] of [['posA',mint],['posB',amber]]){
      const points=samples.map(p=>xy(p[name]));
      path(points,color+'a5',1.5,[5,5]);
      const trail=Array.from({length:41},(_,i)=>xy(data.at(time*i/40)[name]));
      path(trail,color+'88',2);
      for(const idx of [0,100])circle(...points[idx],4,color,false,1);
    }
    const a=xy(r.posA),b=xy(r.posB);
    path([a,b],white,1.2,[3,5]);
    if(Math.hypot(a[0]-b[0],a[1]-b[1])>105){
      ctx.fillStyle='#0c1d30';ctx.fillRect(cx-48,cy-11,96,22);
      label(dec(r.range,2)+' km',cx,cy,white,'center',12);
    }
    marker(g,a,mint,angle,'A');marker(g,b,amber,angle+Math.PI,'B');
    if(Math.hypot(a[0]-b[0],a[1]-b[1])<12)circle(...a,9,mint,false,1.6);
    return scale;
  }
  function orbitView(g,r){
    const {ctx,w,h,path,circle,label}=g;
    const aw=w*.49,cx=aw/2,cy=h*.46,scale=Math.min((aw/2-13)/data.axis,(cy-15)/Math.sqrt(Encounter.R*(2*data.axis-Encounter.R)));
    const earthX=cx+(data.axis-Encounter.R)*scale,earthR=Encounter.R*scale;
    const grad=ctx.createRadialGradient(earthX+earthR*.8,cy-earthR*.45,0,earthX,cy,earthR*1.15);
    grad.addColorStop(0,'#4c9eba');grad.addColorStop(.42,'#1c5b80');grad.addColorStop(1,'#081627');
    ctx.shadowColor='#52a6ff88';ctx.shadowBlur=15;
    circle(earthX,cy,earthR,grad);ctx.shadowBlur=0;
    circle(earthX,cy,earthR,'#72ccedaa',false);
    for(let i=1;i<5;i++){
      ctx.beginPath();ctx.ellipse(earthX,cy,earthR*i*.2,earthR,0,0,Math.PI*2);
      ctx.strokeStyle='#b6e6ff26';ctx.lineWidth=.75;ctx.stroke();
      const k=(i-2.5)*.44,y=earthR*k,x=Math.sqrt(1-k*k)*earthR;
      path([[earthX-x,cy+y],[earthX+x,cy+y]],'#b6e6ff26');
    }
    label('R',earthX,cy,white,'center');
    const d=data.miss/(2*Encounter.R),c=Math.sqrt(1-d*d);
    const plane=([x,y])=>[earthX+x*scale,cy-y*scale];
    path(Array.from({length:241},(_,i)=>{
      const E=Math.PI*i/120;
      return plane([c*(data.axis*Math.cos(E)-(data.axis-Encounter.R)),Math.sqrt(Encounter.R*(2*data.axis-Encounter.R))*Math.sin(E)]);
    }),'#c0ddf2',1.3);
    const a=plane(r.posA),b=plane(r.posB);
    for(const j of [-1,1])path([[earthX+earthR,cy+8*j],[aw+7,cy+j*h*.32]],'#769db6',1,[3,4]);
    circle(...a,4,mint);circle(...b,3,amber);circle(earthX+earthR,cy,10,white,false);
    ctx.save();ctx.translate(aw+7,0);
    ctx.beginPath();ctx.rect(0,0,w-aw-7,h-32);ctx.clip();
    const mag=closeView({...g,w:w-aw-7},r,true)/scale;ctx.restore();
    path([[aw+7,16],[aw+7,h-32]],'#65829777');
    label('× '+Math.round(mag),aw+17,16,dim);
  }
  const chartPad=43;
  function chart(){
    const g=surface('history'),{ctx,w,h,path,circle,label}=g;
    const max=Math.ceil(Math.max(data.first,data.last,450)*1.07/50)*50;
    const X=t=>chartPad+(w-chartPad-21)*t/data.gap,Y=v=>h-27-(h-45)*v/max;
    const left=X(0),right=X(data.gap),floor=Y(0);
    for(const v of [0,max/2,max]){
      path([[left,Y(v)],[right,Y(v)]],'#779aba35');
      if(Math.abs(Y(v)-Y(450))>=12)label(String(v),left-8,Y(v),dim,'right',10);
    }
    path([[left,Y(450)],[right,Y(450)]],amber+'aa',1,[4,4]);label('450',left-8,Y(450),amber,'right',10);
    const points=Array.from({length:181},(_,i)=>{const t=data.gap*i/180;return [X(t),Y(data.at(t).range)]});
    points.push([X(data.closest),Y(data.miss)]);points.sort((a,b)=>a[0]-b[0]);
    const fade=ctx.createLinearGradient(0,10,0,floor);
    fade.addColorStop(0,mint+'34');fade.addColorStop(1,mint+'03');
    ctx.beginPath();ctx.moveTo(left,floor);points.forEach(([x,y])=>ctx.lineTo(x,y));ctx.lineTo(right,floor);ctx.fillStyle=fade;ctx.fill();
    path(points,mint,2);
    for(let i=0;i<=4;i++){
      const t=data.gap*i/4;
      label(Number(t.toFixed(2))+'s',X(t),h-11,dim,'center',10);
    }
    for(const t of [0,data.gap])circle(X(t),Y(data.at(t).range),3.6,mint);
    path([[X(time),13],[X(time),floor]],white+'aa',1);
    circle(X(time),Y(data.at(time).range),5,white);
    circle(X(time),Y(data.at(time).range),2.8,'#162244');
  }
  function draw(){
    const r=data.at(time),g=surface('sky');
    backdrop(g);
    if(overview)orbitView(g,r);else closeView(g,r);
    chart();
    text('elapsed',dec(time,2)+' s');text('range',dec(r.range,4)+' km');text('speed',dec(r.relativeSpeed,3)+' km/s');
    $('time').value=10000*time/data.gap;progress($('time'));
    $('time').setAttribute('aria-valuetext',dec(time,2)+' seconds, '+dec(r.range,4)+' kilometres');
  }
  function stop(){
    playing=false;cancelAnimationFrame(frame);previous=0;
    text('play','▶ Play');$('play').setAttribute('aria-label','Play encounter');
  }
  function seek(to){ stop();time=Math.max(0,Math.min(data.gap,to));draw() }
  function play(now){
    if(!playing)return;
    if(previous)time=Math.min(data.gap,time+(now-previous)*Number($('rate').value)/1000);
    previous=now;draw();
    if(time>=data.gap)stop();else frame=requestAnimationFrame(play);
  }
  $('play').onclick=()=>{
    if(playing)return stop();
    if(time>=data.gap)time=0;
    playing=true;text('play','Ⅱ Pause');$('play').setAttribute('aria-label','Pause encounter');frame=requestAnimationFrame(play);
  };
  document.addEventListener('visibilitychange',()=>{if(document.hidden)stop()});
  $('time').oninput=()=>seek(data.gap*Number($('time').value)/10000);
  document.querySelectorAll('[data-jump]').forEach(btn=>btn.onclick=()=>seek(({start:0,pass:data.closest,end:data.gap})[btn.dataset.jump]));
  function scrub(e){const r=$('history').getBoundingClientRect();seek(data.gap*(e.clientX-r.left-chartPad)/(r.width-chartPad-21))}
  $('history').onpointerdown=e=>{$('history').setPointerCapture(e.pointerId);scrub(e)};
  $('history').onpointermove=e=>{if($('history').hasPointerCapture(e.pointerId))scrub(e)};
  function view(full){
    overview=full;pressed($('zoom'),!full);pressed($('full'),full);
    text('viewTitle',full?'Orbit plane':'Tangent plane');
    text('projection',full?'Orbit + encounter inset':'Looking down the periapsis axis');draw();
  }
  $('zoom').onclick=()=>view(false);$('full').onclick=()=>view(true);
  function setup(reset=false){
    const fraction=reset?0:time/data.gap;
    const params=Object.fromEntries(controls.map(k=>[k,Number($(k).value)]));params.phase/=100;
    data=Encounter.experiment(params);
    for(const k of controls)progress($(k));
    text('gapOut',data.gap+' s');text('missOut',dec(data.miss,1)+' km');
    text('phaseOut',dec(data.closest,2)+' s');text('axisOut',Number(dec(data.axis,4))+' km');
    for(const k of controls)$(k).setAttribute('aria-valuetext',$(k+'Out').textContent);
    document.querySelectorAll('.preset button').forEach(btn=>{
      const scenario=Encounter.cases[btn.dataset.case];
      pressed(btn,controls.every(k=>data[k]===scenario[k]));
    });
    for(const key of ['first','last','smaller','bound'])text(key,dec(data[key],7)+' km');
    const missed=data.smaller>450;
    let msg=missed?'Both samples exceed 450 km. The filter skips this pair at both times.':'At least one sample is within 450 km. The filter keeps this pair for a closer look.';
    if(data.gap===60 && data.miss===1.5 && data.smaller>539.346){
      msg='The smaller sample exceeds 539.346 km by about '+dec((data.smaller-539.346)*1e5,2)+' cm. The 450 km filter skips both.';
    }
    if(data.miss>1.5)msg+=' This pass is outside 1.5 km.';
    $('message').classList.toggle('pass',!missed);text('message',msg);
    seek(fraction*data.gap);
  }
  function set(params){
    controls.forEach(k=>$(k).value=params[k]*(k==='phase'?100:1));setup(true);
  }
  controls.forEach(k=>$(k).oninput=()=>setup());
  document.querySelectorAll('[data-case]').forEach(btn=>btn.onclick=()=>{
    set(Encounter.cases[btn.dataset.case]);
    if(btn.classList.contains('inline'))document.querySelector('.preset').scrollIntoView();
  });
  $('csv').onclick=()=>{
    const url=URL.createObjectURL(new Blob([Encounter.csv(data)],{type:'text/csv'}));
    const a=document.createElement('a');a.href=url;a.download='encounter-'+data.gap+'s.csv';a.click();
    setTimeout(()=>URL.revokeObjectURL(url),2000);
  };
  $('share').onclick=async()=>{
    stop();
    const url=new URL(location.href);url.search='';url.hash='';
    for(const k of controls)url.searchParams.set(k,data[k]);
    url.searchParams.set('t',time);if(overview)url.searchParams.set('view','orbit');
    try{await navigator.clipboard.writeText(url.href);text('share','Link copied');setTimeout(()=>text('share','Copy link'),1600)}
    catch{window.prompt('Copy this encounter link',url.href)}
  };
  const query=new URLSearchParams(location.search),start={...Encounter.initial};
  for(const k of controls){
    const n=Number(query.get(k));
    if(query.has(k)&&Number.isFinite(n))start[k]=n;
  }
  set(start);
  if(query.get('view')==='orbit')view(true);
  const t=Number(query.get('t'));if(Number.isFinite(t))seek(t);
  new ResizeObserver(draw).observe(document.querySelector('.scene'));
  window.addEventListener('resize',draw);
})();
