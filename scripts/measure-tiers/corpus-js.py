# Builds the jinaga.js corpus from capture.jsonl (hook.js run over jinaga.js's jest suite).
# Keeps specifications built by the model API or parsed from text, excluding the
# generated/property-based suites and the vector round-trip suite, deduplicated by JSON.
import json, sys
cap, out = sys.argv[1], sys.argv[2]
EXCLUDE = {"test/specification/distinctLabelsSpec.ts", "test/authorization/batchAuthorizationPropertySpec.ts", "test/vectors/feedVectorsSpec.ts"}
seen = {}
for l in open(cap):
    r = json.loads(l)
    if r["via"] == "buildFeeds" or r["test"] in EXCLUDE: continue
    k = json.dumps(r["spec"], sort_keys=True)
    if k not in seen: seen[k] = r
with open(out, "w") as o:
    for i, r in enumerate(seen.values()):
        o.write(json.dumps({"id": f"J{i}", "corpus": "jinaga.js", "source": f"{r['test']} :: {r['name']} [{r['via']}]", "spec": r["spec"]}) + "\n")
print(len(seen))
