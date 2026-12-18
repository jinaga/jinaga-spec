// Builds the GitHub Pages site into ../site from the sources in this folder.
//   node explainers/build.mjs
// examples.html is generated from cards/*.json, glossary.json, engine.js and
// engine.css; overview.html and index.html are copied as written.
import {readFileSync, writeFileSync, readdirSync, mkdirSync, copyFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname, join} from 'node:path';

const here = dirname(fileURLToPath(import.meta.url));
const out = join(here, '..', 'site');
const read = f => readFileSync(join(here, f), 'utf8');
const embed = v => JSON.stringify(v).replace(/</g, '\\u003c');

const cards = readdirSync(join(here, 'cards')).filter(f => f.endsWith('.json')).sort()
  .flatMap(f => JSON.parse(read('cards/' + f)));
const gloss = JSON.parse(read('glossary.json'));

const html = `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Jinaga checks, properties and errors by example</title>
<meta name="description" content="Illustrated cards for each check that a Jinaga specification must pass, each property proved about it, and each error found in jinaga.js and jinaga-server.">
<link rel="preconnect" href="https://fonts.googleapis.com"><link href="https://fonts.googleapis.com/css2?family=Space+Grotesk:wght@500;700&family=Inter:wght@400;600&family=JetBrains+Mono:wght@400;600&display=swap" rel="stylesheet">
<style>${read('engine.css')}</style></head><body>
<nav class="top" id="top"></nav>
<header class="band hero"><div class="wrap"><h1>Jinaga checks, properties and errors by example</h1>
<p id="lede"></p></div></header>
<main id="main"></main>
<script type="application/json" id="gloss">${embed(gloss)}</script>
<script type="application/json" id="data">${embed(cards)}</script>
<script>${read('engine.js')}</script>
</body></html>`;

mkdirSync(out, {recursive: true});
writeFileSync(join(out, 'examples.html'), html);
for (const f of ['overview.html', 'index.html']) copyFileSync(join(here, f), join(out, f));
console.log(`built ${cards.length} cards into ${out}`);
