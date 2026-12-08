import json, os, sys
root, out = sys.argv[1], sys.argv[2]
seen = {}
def walk(x, src):
    if isinstance(x, dict):
        if {"given", "matches", "projection"} <= set(x.keys()) and isinstance(x["matches"], list):
            k = json.dumps(x, sort_keys=True)
            if k not in seen: seen[k] = (src, x)
        for v in x.values(): walk(v, src)
    elif isinstance(x, list):
        for v in x: walk(v, src)
for d, _, fs in os.walk(root):
    for f in sorted(fs):
        if f.endswith(".json"):
            p = os.path.join(d, f)
            try: walk(json.load(open(p)), os.path.relpath(p, root))
            except Exception as e: print("skip", p, e, file=sys.stderr)
with open(out, "w") as o:
    for i, (k, (src, x)) in enumerate(seen.items()):
        o.write(json.dumps({"id": f"V{i}", "corpus": "vectors", "source": src, "spec": x}) + "\n")
print(len(seen))
