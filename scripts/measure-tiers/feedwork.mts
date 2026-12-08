// Worker: computes accepted / productFree / bridged / agree for each spec it is sent.
import { parentPort, workerData } from "node:worker_threads";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
const portDir = workerData.portDir;
const imp = (f: string) => import(pathToFileURL(join(portDir, f)).href);
const { buildFeeds } = await imp("feed-builder.ts");
const { isWellFormed, isProductFree, isBridged } = await imp("well-formed.ts");
const { canonFeedsOf } = await imp("canon-order.ts");
const { readKey } = await imp("established.ts");
parentPort!.on("message", ({ i, reduced }) => {
    const r: any = {};
    try { r.wellFormed = isWellFormed(reduced); } catch { r.wellFormed = false; }
    let feeds: any[] | undefined;
    try { feeds = buildFeeds(structuredClone(reduced)); r.accepted = true; } catch (e: any) { r.accepted = false; r.refusal = String(e.message).slice(0, 80); }
    if (feeds) {
        try { r.productFree = isProductFree(structuredClone(reduced)); } catch { r.productFree = null; }
        try { r.bridged = isBridged(structuredClone(reduced)); } catch { r.bridged = null; }
        try {
            const a = new Set(feeds.map(readKey)), b = new Set(canonFeedsOf(structuredClone(reduced)).map(readKey));
            r.agree = a.size === b.size && [...a].every(x => b.has(x));
        } catch (e: any) { r.agree = null; r.agreeError = String(e.message).slice(0, 80); }
    }
    parentPort!.postMessage({ i, r });
});
parentPort!.postMessage({ ready: true });
