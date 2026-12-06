---
name: mutant-first-statement
description: "Write the plausible wrong algorithms as mutants before stating a requirement as a jinaga-spec theorem, and check that the statement rules each one out. Use when turning a requirement (consistency, deferral, append-only, convergence) into a theorem, when restating an existing theorem for a wider scope such as child specifications, or when a proof goes through suspiciously easily."
---

# Mutants before the statement

A theorem can be true of the algorithm and still too weak to say what the
requirement means. The first child-specification version of `feeds_defer` kept
PR #42's wording, proved, and let through the mutant "an excluding feed goes
on to child specifications" — the exact bug deferral exists to prevent. It had
to be restated and proved again. Mutants are cheap; a second proof is not.

## Steps

1. **List the wrong algorithms** a reasonable implementer might write. Each
   should break the requirement in one way. Sources:
   - real bugs in jinaga.js or jinaga-server (`docs/findings.md`);
   - each rule of the algorithm, dropped or inverted (no filters, no restoring
     feeds, excluding feeds don't stop);
   - each rule applied in the wrong scope (child feeds without the parent's
     filters, excluding feeds going on to children);
   - designs the user rejected (feeds: "levels", which breaks deferral).

2. **Add them to the check file**, not the spec: a field on the `Mutant`
   structure and an entry in `mutants : List (String × Mutant)` in
   `CheckFeeds.lean` (or `Check.lean`/`CheckInverse.lean`), keeping one
   parameterized definition as `CLAUDE.md` requires.

3. **Write the statement**, then, for each mutant, say in one line which part
   of the statement it violates. If you can't point to one, the statement is
   too weak — strengthen it before proving.

4. **Check the statement on vectors, as written**: the same quantifiers and
   the same scope (per descendant, not top level only). For each mutant,
   write the smallest input that exposes it as a named case
   (`FeedCases.lean`, `InverseCases.lean`, the content cases, or a named
   counterexample in the check file), and confirm the real algorithm passes
   every case and each mutant fails one:

   ```bash
   lake exe vectors && lake exe check-feeds mutants
   ```

   (or `check mutants`, `check-inverse mutants`). `scripts/verify.sh` fails
   unless every mutant is caught by a named vector. A mutant no case catches
   means the cases miss the input that exposes it (add one) or the statement
   doesn't cover it (back to step 3).

   There are no randomized runs of proved statements (jinaga-spec#106). Until
   the statement is proved, a short randomized claim check in
   `scripts/verify.sh` may stand in for the proof; remove it once the proof
   compiles.

5. **If the strongest form fails a vector**, weaken it to the strongest form
   that holds, record the counterexample vector, and write the weaker form's
   meaning in `docs/findings.md` (as with "withheld while every witness
   stands", which fails four levels deep).

6. **Only now prove it.** Record the mutants and the vector that catches each in `docs/findings.md`.
