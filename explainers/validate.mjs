// Checks the card data before the site is built.
//   node explainers/validate.mjs
import {readFileSync, readdirSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname, join} from 'node:path';

const here = dirname(fileURLToPath(import.meta.url));
let bad = 0;
const err = m => { console.log('ERR', m); bad++; };

const files = readdirSync(join(here, 'cards')).filter(f => f.endsWith('.json')).sort();
const ids = new Set();
let total = 0;
for (const f of files) {
  const raw = readFileSync(join(here, 'cards', f), 'utf8');
  if (raw.includes('—')) err(`${f}: contains an em dash`);
  for (const c of JSON.parse(raw)) {
    total++;
    if (!c.id || ids.has(c.id)) err(`${f}: duplicate or missing id ${c.id}`);
    ids.add(c.id);
    for (const k of ['kind', 'title', 'say', 'fine', 'provenance']) if (!c[k]) err(`${c.id}: missing ${k}`);
    if (!['check', 'property', 'error'].includes(c.kind)) err(`${c.id}: kind ${c.kind}`);
    if (c.fail && !(c.fail.lines && c.pass?.lines)) err(`${c.id}: needs fail and pass lines`);
    if (c.kind === 'check' && !c.fail) err(`${c.id}: a check needs fail and pass`);
    if (c.steps) {
      if (!c.nodes || !c.edges || !c.lanes) err(`${c.id}: nodes, edges and lanes are required with steps`);
      const lanes = c.lanes.length;
      c.steps.forEach((s, i) => {
        if (!s.cap || !Array.isArray(s.shows) || s.lanes?.length !== lanes) err(`${c.id}: step ${i + 1} shape`);
      });
      const nodeIds = new Set(c.nodes.map(n => n.id));
      for (const [a, b] of c.edges) if (!nodeIds.has(a) || !nodeIds.has(b)) err(`${c.id}: edge ${a}->${b}`);
      if (c.steps.length < Math.max(...c.nodes.map(n => n.at))) err(`${c.id}: fewer steps than the last arrival`);
    }
    if (c.kind === 'error' && !(c.experience && c.issue)) err(`${c.id}: an error needs experience and issue`);
    if (c.kind === 'error' && c.steps && c.lanes.length !== 2) err(`${c.id}: an error with steps needs two lanes`);
  }
}

for (const g of JSON.parse(readFileSync(join(here, 'glossary.json'), 'utf8'))) {
  try { new RegExp(g.re, 'i'); } catch { err(`glossary ${g.id}: bad pattern`); }
  if (!g.def) err(`glossary ${g.id}: no definition`);
}

console.log(bad ? `${bad} problems` : `ok ${total} cards`);
process.exit(bad ? 1 : 0);
