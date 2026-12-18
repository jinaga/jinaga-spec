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

// Warn on reduced relative clauses whose subject is a quantifier or a noun
// phrase ("a label nothing declares", "a check a specification must pass"):
// a first reading can take the subject for an object. The sentence-clarity
// rule is to restore "that" or reword. A warning is a prompt to reread, not an
// error: short clear clauses ("the book I read") are fine, and the pattern
// cannot tell a noun from a verb, so it also flags some sentences that are fine.
const prose = [];
const notProse = new Set(['lines', 'id', 're', 'vector', 'theorem', 'k', 't', 'experience']);
const walk = (v, where, key) => {
  if (typeof v === 'string') { if (!notProse.has(key)) prose.push([where, v]); }
  else if (Array.isArray(v)) v.forEach(x => walk(x, where, key));
  else if (v && typeof v === 'object') for (const k in v) walk(v[k], where, k);
};
for (const f of files) walk(JSON.parse(readFileSync(join(here, 'cards', f), 'utf8')), f, '');
walk(JSON.parse(readFileSync(join(here, 'glossary.json'), 'utf8')), 'glossary.json', '');
for (const f of ['overview.html', 'index.html'])
  prose.push([f, readFileSync(join(here, f), 'utf8').replace(/<style[\s\S]*?<\/style>/g, '').replace(/<[^>]+>/g, ' ')]);
for (const f of ['engine.js', 'build.mjs'])
  for (const m of readFileSync(join(here, f), 'utf8').matchAll(/(['"`])((?:(?!\1)[\s\S]){12,})\1/g)) prose.push([f, m[2]]);

const DET = String.raw`(?:\d+|a|an|the|each|every|any|no|one|two|three|four|five|six|whose|its|their|[\w-]+['’]s)`;
const QUANT = String.raw`(?:nothing|nobody|no one|(?:no|every|each|any) (?!longer\b|more\b|matter\b)[a-z][\w-]*)`;
const NP = String.raw`(?:(?:the|a|an|its|their|its own) (?:[\w-]+ )?(?!that\b|which\b|who\b)[a-z][\w-]*|[\w.-]+['’]s [a-z][\w-]*|/[\w/]+)`;
const AUX = String.raw`(?:must|can|cannot|may|might|will|would|should|does|did|has|have|had)`;
const VERB = String.raw`(?:${AUX}|[a-z]+s|[a-z]+ed|guarantee|refuse|accept|reject|need|hold|read|send|name|join|make|find)`;
// head noun after a determiner (with at most one modifier) or at a sentence start,
// followed by a quantifier subject and any verb, or a noun-phrase subject and an auxiliary
const reduced = new RegExp(String.raw`(?<=(?:^|[.:;!?]\s+|\b${DET}\s+)(?:[a-z][\w-]*\s+)?)([A-Za-z][\w-]*)(?=\s+(?:${QUANT}\s+${VERB}|${NP}\s+(?:${AUX}|makes|refuse|guarantees?|accept|reject))\b)`, 'gi');
const notNoun = /^(?:of|in|on|to|for|by|with|from|at|as|and|or|but|is|are|was|were|be|been|has|have|had|does|do|did|that|which|who|whose|what|when|where|while|if|unless|whether|so|than|then|not|only|also|both|before|after|into|onto|through|per|between|beside|without|until|since|because|across|over|under|about|once|now|here|there|still|just|even|all|same|other|first|second|last|next|new|own|more|less|why|how|step|time|order|way|case|one|two|three|four|five|six|a|an|the|its|their|this|each|every|any|no)$|ly$|ing$/i;
const isDet = new RegExp(String.raw`^${DET}$`, 'i');
// Sentences read and accepted: the pattern flags them, but they parse one way.
const reviewed = ['A cascade pipeline’s output'];
let warnings = 0;
for (const [where, text] of prose) for (const m of text.matchAll(reduced)) {
  if (notNoun.test(m[1])) continue;
  // a modifier before the head is allowed only for a singular head: "the stream holds" is a verb
  const before = text.slice(0, m.index).trimEnd().split(/\s+/).pop() || '';
  if (before && !isDet.test(before) && !/[.:;!?]$/.test(before) && (notNoun.test(before) || /s$/.test(m[1]))) continue;
  if (reviewed.some(r => text.slice(Math.max(0, m.index - 2), m.index + r.length + 2).includes(r))) continue;
  console.log(`WARN ${where}: reduced relative, restore "that" or reword: …${text.slice(Math.max(0, m.index - 25), m.index + 60).replace(/\s+/g, ' ')}…`);
  warnings++;
}

console.log(bad ? `${bad} problems` : `ok ${total} cards`, warnings ? `(${warnings} clarity warnings to reread)` : '');
process.exit(bad ? 1 : 0);
