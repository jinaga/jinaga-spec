{
const cards=JSON.parse(document.getElementById('data').textContent);
const GL=JSON.parse(document.getElementById('gloss').textContent);
const NOLINK=new Set(['fact','read','match','feed','given','condition','projection','predecessor','connected','split']);
const GLS=GL.filter(g=>!NOLINK.has(g.id)).map(g=>({...g,rx:new RegExp('\\b(?:'+g.re+')\\b','i'),len:Math.max(...g.re.split('|').map(x=>x.length))})).sort((a,b)=>b.len-a.len);
function linkify(html,used){
 for(const g of GLS){if(used.has(g.id))continue;
  const t=String(html).split(/(<[^>]+>)/);let inA=0,done=false;
  for(let i=0;i<t.length&&!done;i++){const x=t[i];
   if(x[0]==='<'){if(/^<a[\s>]/i.test(x)||/^<code[\s>]/i.test(x))inA++;else if(/^<\/(a|code)>/i.test(x))inA--;continue}
   if(inA>0)continue;const m=g.rx.exec(x);
   if(m){t[i]=x.slice(0,m.index)+`<a class="term" href="#term-${g.id}" title="${esc(g.def)}">${m[0]}</a>`+x.slice(m.index+m[0].length);used.add(g.id);done=true}}
  html=t.join('')}
 return html}
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const $=id=>document.getElementById(id);
const code=lines=>(lines||[]).map(l=>{const t=Array.isArray(l)?l[0]:l,c=Array.isArray(l)?l[1]:'';return c?`<span class="${c}">${esc(t)}</span>`:esc(t)}).join('\n');
const EXP={leak:['A user sees data they should not','The library sends facts that the proven feeds withhold.'],
stale:['The screen is missing or wrong','A result never arrives, or a client holds rows that its own store rejects.'],
crash:['The app errors','A valid specification throws instead of running.'],
badspec:['A specification is wrongly accepted or refused','The library accepts a specification that the proofs refuse, or refuses one they accept.'],
identity:['One meaning gets two identities','Two writings of one read, or one writing on two machines, get different feeds or hashes.']};
const GROUPS=[['check','Checks','Each check is an executable function. A refused specification sits beside the smallest accepted one, with the differing line marked.'],
['property','Properties','Each property is stated in plain words and then stepped through, one arriving fact at a time. Green facts are sent to a client that subscribes at that step.'],
['error','Errors','Each error shows the proven feeds beside the library. A red fact is one the library sends and the proofs withhold. A dashed red fact is one the proofs send and the library omits.']];
const by=k=>cards.filter(c=>c.kind===k);
let uid=0;

function layout(nodes,edges){
 const out={};for(const n of nodes)out[n.id]=[];for(const [a,b] of edges)out[a]?.push(b);
 const memo={};const depth=id=>memo[id]??=(out[id].length?1+Math.max(...out[id].map(depth)):0);
 const layers={};for(const n of nodes)(layers[depth(n.id)]??=[]).push(n);
 const keys=Object.keys(layers).map(Number).sort((a,b)=>a-b);const W=600,H=96;
 const pos={};keys.forEach((d,i)=>{const bar=n=>{const q=out[n.id].map(t=>pos[t]?.x).filter(x=>x!=null);return q.length?q.reduce((a,b)=>a+b)/q.length:W/2};
  const L=layers[d].sort((a,b)=>bar(a)-bar(b)||a.at-b.at||a.id-b.id);const bw=Math.min(128,W/L.length-10);
  L.forEach((n,j)=>pos[n.id]={...n,x:W*(j+.5)/L.length,y:30+i*H,w:bw})});
 return {pos,h:30+keys.length*H+10};
}
function draw(svg,card,lay,n,lane){
 const {pos,h}=lay;svg.setAttribute('viewBox',`0 0 600 ${h}`);
 const st=id=>{const nd=pos[id];if(nd.at>n)return{k:'future'};const s=card.steps[n-1].lanes[lane][id];return s||(nd.given?{k:'given',l:'given'}:{k:'held',l:''})};
 let s=`<defs><marker id="ah${svg.id}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="currentColor"/></marker></defs>`;
 for(const [a,b] of card.edges){const A=pos[a],B=pos[b];if(A.at>n||B.at>n)continue;
  const dx=B.x-A.x,dy=B.y-A.y,L=Math.hypot(dx,dy),ux=dx/L,uy=dy/L;
  s+=`<line x1="${A.x+ux*Math.min(30,A.w/2)}" y1="${A.y+uy*24}" x2="${B.x-ux*Math.min(34,B.w/2)}" y2="${B.y-uy*26}" stroke="var(--mut)" stroke-width="1.6" style="color:var(--mut)" marker-end="url(#ah${svg.id})"/>`}
 for(const nd of Object.values(pos)){const q=st(nd.id),w=nd.w,fs=w<100?15:19;
  if(q.k==='future'){s+=`<g opacity=".35"><rect x="${nd.x-w/2}" y="${nd.y-22}" width="${w}" height="44" rx="10" fill="none" stroke="var(--mut)" stroke-dasharray="4 4"/><text x="${nd.x}" y="${nd.y+6}" text-anchor="middle" style="fill:var(--mut);font-size:${fs}px">${esc(nd.t)}</text></g>`;continue}
  const fill={given:'var(--card)',sent:'var(--g)',held:'var(--off)',leak:'var(--red)',miss:'var(--card)'}[q.k]||'var(--off)';
  const stroke={given:'var(--ink)',sent:'var(--g)',held:'var(--line)',leak:'var(--red)',miss:'var(--red)'}[q.k]||'var(--line)';
  const tc=(q.k==='sent'||q.k==='leak')?'#fff':'var(--ink)';
  s+=`<rect x="${nd.x-w/2}" y="${nd.y-22}" width="${w}" height="44" rx="10" fill="${fill}" stroke="${stroke}" stroke-width="2" ${q.k==='miss'?'stroke-dasharray="6 4"':''}/><text x="${nd.x}" y="${nd.y+6}" text-anchor="middle" style="fill:${tc};font-size:${fs}px">${esc(nd.t)}</text>`;
  if(q.l)s+=`<text class="sub" x="${nd.x}" y="${nd.y+40}" text-anchor="middle" style="fill:${q.k==='leak'||q.k==='miss'?'var(--red)':'var(--mut)'};font-size:14px">${esc(q.l)}</text>`}
 svg.innerHTML=s;
}
function fine(c,used){
 const f=c.fine||{},p=[];
 if(f.vector)p.push(`Vector <code>${esc(f.vector)}</code>.`);
 if(f.theorem)p.push(`${c.kind==='check'?'Check':'Proved as'} <code>${esc(f.theorem)}</code>.`);
 if(c.issue){const i=c.issue,repo=i.repo;p.push(i.number?`Issue <a href="https://github.com/jinaga/${esc(repo)}/issues/${i.number}">${esc(repo)}#${i.number}</a>${i.fix?` (fix <a href="https://github.com/jinaga/${esc(repo)}/pull/${String(i.fix).replace('#','')}">${esc(i.fix)}</a>)`:''}.`:(f.note&&/not yet filed/.test(f.note)?'':`Recorded in <code>docs/findings.md</code> and not yet filed.`))}
 if(f.note)p.push(linkify(esc(f.note),used));
 const pv=c.provenance||{};
 p.push(pv.frames==='computed'?'Facts sent at each step were computed by running the port on each prefix of the graph.':pv.frames==='derived'?'Facts sent at each step were derived by hand from the specification.':'');
 return `<p class="fine">${p.filter(Boolean).join(' ')}</p>`;
}
function badge(c){if(!c.issue)return'';const s=c.issue.status;return `<span class="badge ${s==='closed'?'closed':s==='open'?'open':'nf'}">${esc(s)}</span>`}
function pairHtml(c,used){
 const f=c.fail,p=c.pass;
 return `<div class="pair"><div><span class="tag no">${esc(f.tag||'Refused')}</span><pre>${code(f.lines)}</pre><p class="why">${linkify(esc(f.why),used)}</p></div>
<div><span class="tag yes">${esc(p.tag||'Accepted')}</span><pre>${code(p.lines)}</pre><p class="why">${linkify(esc(p.diff),used)}</p></div></div>`;
}
function sliderHtml(id){return `<div class="stage" style="margin-top:16px"><label class="s">Documents <input type="range" id="${id}nd" min="1" max="12" value="6"><output id="${id}ndo">6</output></label>
<label class="s">Tags per document <input type="range" id="${id}nt" min="1" max="6" value="2"><output id="${id}nto">2</output></label>
<div class="pair" style="margin-top:8px"><div><h3>Refused query returns</h3><div class="count" id="${id}cB"></div><div class="mat" id="${id}mB"></div></div><div><h3>Accepted query returns</h3><div class="count" id="${id}cO"></div><div class="mat" id="${id}mO"></div></div></div><p class="cap" id="${id}cap" style="margin-top:12px"></p></div>`}
function wireSlider(id){const f=()=>{const n=+$(id+'nd').value,m=+$(id+'nt').value,T=n*m;$(id+'ndo').textContent=n;$(id+'nto').textContent=m;
 $(id+'cB').textContent=(n*T).toLocaleString()+' rows';$(id+'cO').textContent=T.toLocaleString()+' rows';
 $(id+'mB').style.gridTemplateColumns=`repeat(${T},minmax(0,1fr))`;$(id+'mB').innerHTML='<i></i>'.repeat(n*T);
 $(id+'mO').style.gridTemplateColumns=`repeat(${T},minmax(0,1fr))`;let s='';for(let d=0;d<n;d++)for(let t=0;t<T;t++)s+=Math.floor(t/m)===d?'<i class="ok"></i>':'<i style="background:transparent"></i>';$(id+'mO').innerHTML=s;
 $(id+'cap').innerHTML=`With ${n} documents and ${T} tags, the refused query returns <b>${n*T}</b> rows, one per pairing. The accepted one returns <b>${T}</b>, one per tag, beside its document.`};
 $(id+'nd').addEventListener('input',f);$(id+'nt').addEventListener('input',f);f()}
function stepHtml(c,id){
 const lanes=c.lanes.map((l,i)=>`<div class="lane">${c.lanes.length>1||c.kind==='error'?`<h3>${esc(l)}</h3>`:''}<svg id="${id}s${i}" role="img" aria-label="${esc(l)}: facts at this step"></svg></div>`).join('');
 const spec=(c.spec?.lines?`${c.spec.label?`<p style="margin:0 0 6px;font-size:15px">${esc(c.spec.label)}</p>`:''}<pre>${code(c.spec.lines)}</pre>`:'')+(c.spec2?.lines?`<p style="margin:12px 0 6px;font-size:15px">${esc(c.spec2.label||'')}</p><pre>${code(c.spec2.lines)}</pre>`:'');
 return `<div class="grid"><div>${spec}</div><div class="stage"><div class="ctl"><button id="${id}P" aria-label="Previous step">◀</button><input type="range" id="${id}R" min="1" max="${c.steps.length}" value="${c.start||c.steps.length}" aria-label="Step"><button id="${id}N" aria-label="Next step">▶</button><output id="${id}O"></output></div>
<p class="cap" id="${id}C"></p><div class="lanes">${lanes}</div><div class="shows" id="${id}W"></div></div></div>`}
function wireSteps(c,id){
 const r=$(id+'R'),max=c.steps.length;const lay=layout(c.nodes,c.edges);
 const go=v=>{v=Math.max(1,Math.min(max,v));r.value=v;$(id+'P').disabled=v===1;$(id+'N').disabled=v===max;$(id+'O').textContent=`Step ${v} of ${max}`;
  const s=c.steps[v-1];$(id+'C').innerHTML=s.cap;c.lanes.forEach((_,i)=>draw($(id+'s'+i),c,lay,v,i));
  $(id+'W').innerHTML=`${esc(c.showsLabel||'The query shows:')} `+(s.shows.length?s.shows.map(x=>`<span class="chip">${esc(x)}</span>`).join(''):'<span class="none">no rows</span>')};
 r.addEventListener('input',()=>go(+r.value));$(id+'P').addEventListener('click',()=>go(+r.value-1));$(id+'N').addEventListener('click',()=>go(+r.value+1));
 r.closest('.stage').addEventListener('keydown',e=>{if(e.target===r)return;if(e.key==='ArrowLeft')go(+r.value-1);if(e.key==='ArrowRight')go(+r.value+1)});go(+r.value);
}
const KICK={check:'A check that a specification must pass',property:'A property that the proofs guarantee',error:'An error found in a shipped library'};
function cardHtml(c){
 const id='c'+(uid++)+'_';c._id=id;const used=new Set();const sayH=linkify(esc(c.say),used);
 let body;
 if(c.steps)body=stepHtml(c,id);
 else{body=pairHtml(c,used);if(c.slider||c.check?.slider){c.slider=true;body+=sliderHtml(id)}}
 return `<section class="ex band" id="${esc(c.id)}"><div class="wrap"><div class="kicker">${KICK[c.kind]}${badge(c)}</div><h2>${esc(c.title)}</h2><p class="say">${sayH}</p>${body}${fine(c,used)}</div></section>`;
}
let html='',nav='';
nav+='<a href="#terms">Terms</a>';
html+=`<section class="band" id="terms" style="background:var(--mist)"><div class="wrap"><h2>Terms</h2><p style="max-width:70ch">Each term below is linked at its first use on a card. A <i>read</i> is a query, and the examples use one running domain: a company with projects, documents and members, where documents are deleted and restored, access is granted and revoked, and orders are held or cancelled.</p><dl class="terms">${GL.map(g=>`<div id="term-${g.id}"><dt>${esc(g.term)}</dt><dd>${esc(g.def).replace(/`([^`]+)`/g,'<code>$1</code>')}</dd></div>`).join('')}</dl></div></section>`;
for(const [k,name,intro] of GROUPS){
 const L=by(k);if(!L.length)continue;
 nav+=`<a href="#g-${k}">${name} (${L.length})</a>`;
 html+=`<div class="grp" id="g-${k}"><div class="wrap"><h2>${name}</h2><p>${esc(intro)}</p>`;
 if(k==='error'){for(const e of Object.keys(EXP)){const M=L.filter(c=>c.experience===e);if(!M.length)continue;html+=`<div class="gtitle">${EXP[e][0]} (${M.length})</div><p>${esc(EXP[e][1])}</p><ul class="idx">${M.map(c=>`<li><a href="#${esc(c.id)}">${esc(c.issue?.number?'#'+c.issue.number:'not filed')}: ${esc(c.short||c.title)}</a></li>`).join('')}</ul>`}}
 else html+=`<ul class="idx">${L.map(c=>`<li><a href="#${esc(c.id)}">${esc(c.short||c.title)}</a></li>`).join('')}</ul>`;
 html+='</div></div>';
 const ordered=k==='error'?Object.keys(EXP).flatMap(e=>L.filter(c=>c.experience===e)):L;
 html+=ordered.map(cardHtml).join('');
}
$('main').innerHTML=html;$('top').innerHTML='<a href="./">Home</a>'+nav+'<a href="overview.html">Overview</a>';
$('lede').textContent=`${by('check').length} checks, ${by('property').length} properties and ${by('error').length} errors, each shown on a small fact graph in one running domain. Step controls move through facts arriving one at a time.`;
for(const c of cards){if(c.steps)wireSteps(c,c._id);else if(c.slider)wireSlider(c._id)}
}
