// Extracts specification text from files and parses it with jinaga.js's parser.
// Usage: tsx extract_text.mts <jinaga.js dir> <corpus-name> <out.jsonl> <root> <file>...
import { readFileSync, appendFileSync, writeFileSync } from "node:fs";
import { join, relative } from "node:path";
import { pathToFileURL } from "node:url";
const [jsDir, corpus, out, root, ...files] = process.argv.slice(2);
const { SpecificationParser } = await import(pathToFileURL(join(jsDir, "src/specification/specification-parser.ts")).href);
writeFileSync(out, "");
const seen = new Set<string>();
let n = 0, fails = 0;
function texts(file: string): string[] {
    const raw = readFileSync(file, "utf8");
    if (file.endsWith(".ipynb")) {
        const nb = JSON.parse(raw);
        return nb.cells.flatMap((c: any) => [
            [].concat(c.source ?? []).join(""),
            ...(c.outputs ?? []).flatMap((o: any) => [[].concat(o.text ?? []).join(""), ...Object.values(o.data ?? {}).map((d: any) => [].concat(d).join(""))])
        ]);
    }
    if (file.endsWith(".cs")) return [raw.replace(/""/g, '"').replace(/^([ \t]*)\/\/\/? ?/gm, "$1")];  // verbatim-string doubled quotes
    return [raw];
}
const start = /\(\s*[A-Za-z_]\w*\s*:\s*[A-Za-z_][\w.]*\s*[,)]/g;
for (const file of files) {
    for (const t of texts(file)) {
        for (const m of t.matchAll(start)) {
            const at = m.index!;
            // the parser rejects mid-line junk itself; try every candidate
            try {
                const p = new SpecificationParser(t.slice(at));
                p.skipWhitespace();
                const spec = p.parseSpecification();
                const k = JSON.stringify(spec);
                const line = t.slice(0, at).split("\n").length;
                if (seen.has(k)) continue;
                seen.add(k);
                appendFileSync(out, JSON.stringify({ id: `${corpus}${n++}`, corpus, source: `${relative(root, file)}:${line}`, spec }) + "\n");
            } catch (e: any) { fails++; if (process.env.DEBUG) console.error(relative(root, file), JSON.stringify(t.slice(at, at + 90)), "::", String(e.message).slice(0, 100)); }
        }
    }
}
console.log(`${corpus}: ${n} distinct specifications, ${fails} candidate starts did not parse`);
