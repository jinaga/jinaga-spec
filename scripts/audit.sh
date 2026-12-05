#!/usr/bin/env bash
# The randomized checks, every seed, with the mutant-kill counts. Run it on a
# change to CheckGen.lean or another generator, to a check driver (Check*.lean,
# ContentMutants.lean), or to a definition a mutant targets; scripts/verify.sh
# does not run it. About 25 minutes on four cores.
#
#   scripts/audit.sh
#
# What each check is for (jinaga-spec#106):
#
# * Screening: a statement checked here before it is proved. Once its proof
#   compiles, a random sample of the same Lean definitions adds no evidence;
#   the check stays as a screen for the next change to it.
# * Mutant search: random histories find inputs that catch a mutant. Each
#   mutant must also be caught by a named vector, which scripts/verify.sh
#   requires (`lake exe check mutants`, `check-inverse mutants`,
#   `check-feeds mutants`, and `lake exe vectors` for the content, fact read,
#   stream, cascade and connectivity mutants). A mutant caught here and by no vector
#   needs a vector distilled from the history that catches it.
#
# A claim that is checked but not proved is also checked in scripts/verify.sh,
# at a size that keeps it short, citing the claim, until it is proved
# (`check-feeds claims`); the full check-feeds here covers it at full size.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# The randomized checks are independent processes, so they run side by side,
# slowest first; each one's output is then filtered and printed in the order
# below. A check that fails prints its whole log, and the script stops.
lake build check check-inverse check-feeds check-content
logs="$(mktemp -d)"
pids=()
run() { local log="$1" exe="$2"; shift 2; ".lake/build/bin/$exe" "$@" > "$logs/$log" 2>&1 & pids+=("$!:$log"); }
run content-1 check-content 1
run content-2 check-content 2
run inverse-1 check-inverse 1
run feeds-2 check-feeds 2
run feeds-1 check-feeds 1
for seed in 1 2 3; do run "check-$seed" check "$seed"; done
failed=""
for p in "${pids[@]}"; do wait "${p%%:*}" || failed="$failed ${p#*:}"; done
for log in $failed; do echo "== $log failed"; cat "$logs/$log"; done
[ -z "$failed" ]

echo "== Randomized check of the split, the store and maintenance"
for seed in 1 2 3; do grep -E "specs|cases|maintain|mutant|hoist" "$logs/check-$seed"; done

echo "== Randomized check of inversion"
grep -E "^specifications|^complete|^sound|^by rule|^batches|^exact|caught|^reorder" "$logs/inverse-1"

echo "== Randomized check of feeds"
for seed in 1 2; do grep -E "^new client|^specifications|^shape|^antitone|^cover|^page|^deferral|^exact deferral|caught|^connected|^rule feeds|^writing bound" "$logs/feeds-$seed"; done
for seed in 1 2; do
  grep -q "^writing bound: exceeded on 0 of [1-9]" "$logs/feeds-$seed" || { echo "feeds-$seed: the writing bound was not checked, or exceeded"; exit 1; }
done

echo "== Randomized check of the content store"
for seed in 1 2; do grep -E "^histories|^real|^admits_local|^readFacts_local|^streams|mutant" "$logs/content-$seed"; done
for seed in 1 2; do
  grep -q "^readFacts_local, feed_local, load_local: checked on [1-9]" "$logs/content-$seed" || { echo "content-$seed: T6 on the fact store was not checked"; exit 1; }
done
echo "OK"
