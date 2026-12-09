#!/usr/bin/env bash
# Measures the tiers of jinaga-spec#165 (docs/tiers.md) on four corpora: the
# specifications in this repository's vectors, the ones jinaga.js's own test
# suite builds, the ones in jinaga.net's tests, and the ones written in the
# documentation of jinaga.js, jinaga.net and jinaga-server.
#
#   JINAGA_JS=/path/to/jinaga.js JINAGA_NET=/path/to/jinaga.net \
#   JINAGA_SERVER=/path/to/jinaga-server scripts/measure-tiers/run.sh [outdir]
#
# Each path defaults to a sibling checkout of this repository. jinaga.js must
# have had `npm ci`; its parser reads the text in the other repositories, and
# its test suite runs once with hook.js recording every specification it
# builds. A corpus whose checkout is missing is skipped. Not part of
# scripts/verify.sh: it runs jinaga.js's test suite, and reads checkouts at
# whatever commit they are.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
parent="$(dirname "$repo")"
out="$(mkdir -p "${1:-$repo/.measure}" && cd "${1:-$repo/.measure}" && pwd)"
js="${JINAGA_JS:-$parent/jinaga.js}"
net="${JINAGA_NET:-$parent/jinaga.net}"
server="${JINAGA_SERVER:-$parent/jinaga-server}"
port="$repo/ports/typescript"
tsx="$port/node_modules/.bin/tsx"
[ -x "$tsx" ] || (cd "$port" && npm ci --silent)
[ -d "$js/src/specification" ] || { echo "no jinaga.js checkout at $js (JINAGA_JS)"; exit 1; }

echo "== vectors"
python3 "$here/corpus-vectors.py" "$repo/vectors" "$out/corpus-vectors.jsonl"

echo "== jinaga.js test suite (with hook.js)"
rm -f "$out/capture.jsonl"
cat > "$out/jest.capture.config.js" <<JS
const base = require("$js/jest.config.js");
module.exports = { ...base, rootDir: "$js", reporters: ["default"],
  setupFilesAfterEnv: [...(base.setupFilesAfterEnv ?? []), "$here/hook.js"] };
JS
(cd "$js" && JINAGA_JS="$js" CAPTURE_OUT="$out/capture.jsonl" npx jest --silent --config "$out/jest.capture.config.js" > "$out/jest.log" 2>&1) ||
  echo "   (some jinaga.js tests failed; see $out/jest.log)"
python3 "$here/corpus-js.py" "$out/capture.jsonl" "$out/corpus-js.jsonl"

corpora=(vectors js)
if [ -d "$net" ]; then
  echo "== jinaga.net tests"
  mapfile -t files < <(find "$net/Jinaga.Test" -name '*.cs' -not -path '*/bin/*' -not -path '*/obj/*' | sort)
  (cd "$port" && "$tsx" "$here/extract-text.mts" "$js" N "$out/corpus-net.jsonl" "$net" "${files[@]}")
  corpora+=(net)
fi
echo "== documentation"
docs=()
for d in "$js/documentation" "$net/Documentation" "$net/.claude" "$server/docs"; do
  [ -d "$d" ] && mapfile -t -O "${#docs[@]}" docs < <(find "$d" \( -name '*.md' -o -name '*.ipynb' -o -name '*.cs' -o -name '*.ts' \) | sort)
done
(cd "$port" && "$tsx" "$here/extract-text.mts" "$js" D "$out/corpus-docs.jsonl" "$parent" "${docs[@]}")
corpora+=(docs)

for c in "${corpora[@]}"; do
  echo "== measuring $c"
  (cd "$port" && "$tsx" "$here/measure.mts" "$port" "$out/corpus-$c.jsonl" "$out/out-$c.json")
done
python3 "$here/summarize.py" $(for c in "${corpora[@]}"; do echo "$out/out-$c.json"; done) | tee "$out/summary.txt"

# The fifth tier's order dependence (docs/tiers.md, T5): each specification's
# writings, the dependent cut and the distribution model, on the corpora, the
# hand-built T5 specifications beside this script, and 300 random ones from
# each seed in ORDER_SEEDS (each seed takes several minutes; set it empty to
# skip them).
echo "== order dependence (order.mts)"
(cd "$port" && "$tsx" "$here/order.mts" "$port" 0 1 $(for c in "${corpora[@]}"; do echo "$out/corpus-$c.jsonl"; done) \
  "$here/t5-hand.jsonl") | tee "$out/order-corpora.txt"
for seed in ${ORDER_SEEDS-31 32 33 34}; do
  (cd "$port" && "$tsx" "$here/order.mts" "$port" 300 "$seed") > "$out/order-random-$seed.txt"
  echo "   random, seed $seed: $out/order-random-$seed.txt"
done

# The sixth tier (docs/tiers.md, T6): the same, with each level's matches
# reordered too (MATCHES=1), on the corpora, both hand-built files and 300
# random forked specifications from each seed in FORK_SEEDS (GEN=forks). Each
# reports the excess of the written cut over the dependent cut (cost.mts).
echo "== forks: order dependence and excess (order.mts, MATCHES=1)"
(cd "$port" && MATCHES=1 "$tsx" "$here/order.mts" "$port" 0 1 $(for c in "${corpora[@]}"; do echo "$out/corpus-$c.jsonl"; done) \
  "$here/t5-hand.jsonl" "$here/t6-hand.jsonl") | tee "$out/forks-corpora.txt"
for seed in ${FORK_SEEDS-41 42 43 44}; do
  (cd "$port" && GEN=forks MATCHES=1 "$tsx" "$here/order.mts" "$port" 300 "$seed") > "$out/forks-random-$seed.txt"
  echo "   random forks, seed $seed: $out/forks-random-$seed.txt"
done

# The dependent cut (docs/tiers.md, T7): what each cut costs (K, feed by
# feed) and delivers, distinct facts and rows, on seeded graphs that vary the co-occurrence of sibling
# conditions' witnesses (p = 0, 0.5, 1) and the fan-out (1 to 3), on the
# corpora, both hand-built files and 100 random T5 and forked specifications
# from each seed in DELIVER_SEEDS (deliver.mts).
echo "== what each cut delivers (order.mts, DELIVER=1)"
(cd "$port" && DELIVER=1 MATCHES=1 "$tsx" "$here/order.mts" "$port" 0 1 $(for c in "${corpora[@]}"; do echo "$out/corpus-$c.jsonl"; done) \
  "$here/t5-hand.jsonl" "$here/t6-hand.jsonl") > "$out/deliver-corpora.txt"
echo "   corpora: $out/deliver-corpora.txt"
for seed in ${DELIVER_SEEDS-51 52}; do
  (cd "$port" && DELIVER=1 MATCHES=1 "$tsx" "$here/order.mts" "$port" 100 "$seed") > "$out/deliver-random-$seed.txt"
  (cd "$port" && GEN=forks DELIVER=1 MATCHES=1 "$tsx" "$here/order.mts" "$port" 100 "$seed") > "$out/deliver-forks-$seed.txt"
  echo "   random, seed $seed: $out/deliver-random-$seed.txt, $out/deliver-forks-$seed.txt"
done
