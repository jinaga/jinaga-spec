# Usage: python3 summarize.py out-*.json
# Prints, per corpus, the first two tiers (the chain rule, `chain`, and the
# polar chain rule, `polarChain`, with the specifications it adds), the fourth
# (the context-chain rule, `contextChain`), and the phase-0
# relaxations: how many specifications each accepts, of those buildFeeds
# accepts, and among them how many have feeds cut as written that differ from
# the canonical order, or a product feed, and how many the per-specification
# time budget cut short (their agreement and products unknown; they still
# count as accepted, which buildFeeds decides outside the budget); and the
# reasons each refuses.
# Writes all.csv beside the first input.
import json, sys, collections, csv, os
rows = [r for p in sys.argv[1:] for r in json.load(open(p))]
tiers = ["strict", "pos", "gate", "extra", "neg", "fork", "many", "all"]
labels = {"strict": "Strict walk", "pos": "Any number of positive conditions, at most one negative",
  "gate": "One condition on one given (gate match)", "extra": "Extra joins to givens or context",
  "neg": "Several negative conditions on a match", "fork": "Forks at unknowns (join any earlier match)",
  "many": "Many conditions per match", "all": "All of the above"}
def corpus_of(r):
    if r["corpus"] == "N": return "jinaga.net tests"
    if r["corpus"] == "D": return "Docs"
    return r["corpus"]
by = collections.defaultdict(list)
for r in rows: by[corpus_of(r)].append(r)
for c, rs in by.items():
    acc = [r for r in rs if r.get("accepted")]
    gc = [r for r in rs if r.get("givenConditions")]
    to = [r for r in rs if r.get("timeout")]
    print(f"\n### {c}: {len(rs)} distinct, {len(acc)} accepted by buildFeeds (after reduceGivenConditions); "
          f"{len(gc)} with given conditions ({sum(1 for r in gc if r.get('accepted'))} accepted); timeouts {len(to)}")
    print(f"  over accepted: agree {sum(1 for r in acc if r.get('agree'))}, PF&Bridged {sum(1 for r in acc if r.get('productFree') and r.get('bridged'))}, "
          f"PF {sum(1 for r in acc if r.get('productFree'))}, Bridged {sum(1 for r in acc if r.get('bridged'))}")
    ch = [r for r in acc if not r.get("chain")]
    print(f"  T1 (isChain): accepted {len(ch)}/{len(acc)}; written != canonical {sum(1 for r in ch if r.get('agree') is False)}; "
          f"products {sum(1 for r in ch if r.get('productFree') is False or r.get('bridged') is False)}; timeouts {sum(1 for r in ch if r.get('timeout'))}")
    t4 = [r for r in acc if not r.get("contextChain")]
    print(f"  T4 (isContextChain, renamed apart): accepted {len(t4)}/{len(acc)} (+{len([r for r in t4 if r.get('chain')])} over T1, "
          f"+{len([r for r in t4 if r.get('polarChain')])} over T2; T2 inside T4: {all(not r.get('contextChain') for r in acc if not r.get('polarChain'))}); "
          f"sorted feeds != canonical {sum(1 for r in t4 if r.get('ctxSorted') is False)}; keys differ {sum(1 for r in t4 if r.get('ctxKeys') is False)}; "
          f"products {sum(1 for r in t4 if r.get('productFree') is False or r.get('bridged') is False)}; timeouts {sum(1 for r in t4 if r.get('timeout'))}")
    t5 = [r for r in acc if not r.get("several")]
    print(f"  T5 (isContextChainBy true, renamed apart): accepted {len(t5)}/{len(acc)} (+{len([r for r in t5 if r.get('contextChain')])} over T4; "
          f"T4 inside T5: {all(not r.get('several') for r in t4)}); written keys != canonical {sum(1 for r in t5 if r.get('t5Keys') is False)}; "
          f"written feed products {sum(1 for r in t5 if r.get('t5Linked') is False)}; level products {sum(1 for r in t5 if r.get('productFree') is False)}; "
          f"timeouts {sum(1 for r in t5 if r.get('timeout'))}")
    print("    T5 gains over T4:", [r["source"][:70] for r in t5 if r.get("contextChain")])
    t6 = [r for r in acc if not r.get("forks")]
    ex = [r for r in t6 if (r.get("t6Excess") or {}).get("n")]
    print(f"  T6 (isForked, renamed apart): accepted {len(t6)}/{len(acc)} (+{len([r for r in t6 if r.get('several')])} over T5; "
          f"T5 inside T6: {all(not r.get('forks') for r in t5)}); written keys != canonical {sum(1 for r in t6 if r.get('t6Keys') is False)}; "
          f"written feed products {sum(1 for r in t6 if r.get('t6Linked') is False)}; level products {sum(1 for r in t6 if r.get('productFree') is False)}; "
          f"timeouts {sum(1 for r in t6 if r.get('timeout'))}; written cut costlier than the dependent cut {len(ex)} "
          f"(of them T6 gains {len([r for r in ex if r.get('several')])}; largest excess {max([r['t6Excess']['max'] for r in ex], default=0)}; "
          f"feed lists of other lengths {sum(1 for r in t6 if 't6Excess' in r and r['t6Excess'] is None)})")
    print("    T6 gains over T5:", [f"{r['id']} {r['source'][:70]}" for r in t6 if r.get("several")])
    print("    T6 excess:", [f"{r['id']} {r['source'][:70]} {r['t6Excess']}" for r in ex])
    cc = collections.Counter(x for r in acc for x in set(r.get("forks") or []))
    print("  T6 refusals by clause (specifications):", cc.most_common())
    cc = collections.Counter(x for r in acc for x in set(r.get("forkKinds") or []))
    print("  T6 refusals by place (specifications):", cc.most_common())
    cj = collections.Counter(x for r in acc if r.get("t6RefusedJoined") for x in set(r.get("forkKinds") or []))
    print("  T6 refusals by place, of them with every written feed and level joined:", cj.most_common())
    print("  T6 refused with every written feed and level joined:",
          [f"{r['id']} {r['source'][:60]}" for r in acc if r.get("t6RefusedJoined")])
    print("    T4 gains over T2:", [r["source"][:70] for r in t4 if r.get("polarChain")])
    cc = collections.Counter(x for r in acc for x in set(r.get("chain") or []))
    print("  T1 refusals by clause (specifications):", cc.most_common())
    cc = collections.Counter(x for r in acc for x in set(r.get("contextChain") or []))
    print("  T4 refusals by clause (specifications):", cc.most_common())
    pc = [r for r in acc if not r.get("polarChain")]
    print(f"  T2 (isPolarChain): accepted {len(pc)}/{len(acc)}; written != canonical {sum(1 for r in pc if r.get('agree') is False)}; "
          f"products {sum(1 for r in pc if r.get('productFree') is False or r.get('bridged') is False)}; timeouts {sum(1 for r in pc if r.get('timeout'))}")
    print("  T2 newly accepted:", [f"{r['id']} {r['source']}" for r in pc if r.get("chain")])
    cc = collections.Counter(x for r in acc for x in set(r.get("polarChain") or []))
    print("  T2 refusals by clause (specifications):", cc.most_common())
    # The third tier: through the gate, a chain. Its feed facts are the gated
    # specification's where the gate changes it.
    facts = lambda r: r.get("gated") or r
    t3 = [r for r in acc if not r.get("gate")]
    t3new = [r for r in t3 if r.get("chain")]
    print(f"  T3 (isGateChain): accepted {len(t3)}/{len(acc)} (T1 refuses {len(t3new)} of them; T1 accepted and T3 refuses {sum(1 for r in ch if r.get('gate'))}); "
          f"written != canonical {sum(1 for r in t3 if facts(r).get('agree') is False)}; "
          f"products {sum(1 for r in t3 if facts(r).get('productFree') is False or facts(r).get('bridged') is False)}; timeouts {sum(1 for r in t3 if facts(r).get('timeout'))}")
    print("    T3 newly accepts:", [r["source"][:70] for r in t3new])
    gacc = [r for r in acc if r.get("givenConditions")]
    print(f"    with given conditions: {len(gacc)} accepted by buildFeeds; reduction bridged {sum(1 for r in gacc if r.get('bridged'))}, gated bridged {sum(1 for r in gacc if facts(r).get('bridged'))}; "
          f"T3 refusals by clause: {collections.Counter(x for r in gacc for x in set(r.get('gate') or [])).most_common()}")
    print("| Rule | Accepted (A) | Accepted (B) | Written != canonical (A) | Products (A) | Timeouts (A) |")
    for t in tiers:
        a = [r for r in acc if not r["tiers"][t + "A"]]
        b = [r for r in acc if not r["tiers"][t + "B"]]
        wc = [r for r in a if r.get("agree") is False]
        pr = [r for r in a if r.get("productFree") is False or r.get("bridged") is False]
        to_ = [r for r in a if r.get("timeout")]
        print(f"| {labels[t]} | {len(a)} | {len(b)} | {len(wc)} | {len(pr)} | {len(to_)} |")
        if t != "strict" and (wc or pr):
            print("    w!=c:", [r["source"][:70] for r in wc][:8]); print("    prod:", [r["source"][:70] for r in pr][:8])
    # reasons strict refuses (accepted specs)
    rc = collections.Counter(x for r in acc for x in r["tiers"]["strictA"])
    print("  strict refusal reasons (specs):", rc.most_common())
    # single-reason refusals: which relaxation alone fixes
    fix = collections.Counter()
    for r in acc:
        if not r["tiers"]["strictA"]: continue
        f = [t for t in tiers[1:-1] if not r["tiers"][t + "A"]]
        fix[",".join(f) if f else ("all" if not r["tiers"]["allA"] else "none")] += 1
    print("  refused by strict; first tier that alone accepts:", fix.most_common())
    diff = [r for r in acc if any(bool(r["tiers"][t + "A"]) != bool(r["tiers"][t + "B"]) for t in tiers)]
    print(f"  A/B differ on {len(diff)}:")
    for r in diff:
        print("   ", r["source"][:90], {t: ("A" if not r["tiers"][t+"A"] else "") + ("B" if not r["tiers"][t+"B"] else "") for t in tiers if bool(r["tiers"][t+"A"]) != bool(r["tiers"][t+"B"])}, r["tiers"]["strictB"])
with open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), "all.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["id", "corpus", "source", "givenConditions", "wellFormed", "accepted", "productFree", "bridged", "writtenEqualsCanonical", "timeout", "chainRefusals", "polarChainRefusals", "contextChainRefusals"]
               + [t + v for t in tiers for v in "AB"] + ["strictReasonsA", "allReasonsA"])
    for r in rows:
        w.writerow([r["id"], corpus_of(r), r["source"], r.get("givenConditions"), r.get("wellFormed"), r.get("accepted"), r.get("productFree"), r.get("bridged"), r.get("agree"), r.get("timeout", False), ";".join(r.get("chain") or []), ";".join(r.get("polarChain") or []), ";".join(r.get("contextChain") or [])]
                   + [not r.get("tiers", {}).get(t + v, ["x"]) for t in tiers for v in "AB"]
                   + [";".join(r.get("tiers", {}).get("strictA", [])), ";".join(r.get("tiers", {}).get("allA", []))])
