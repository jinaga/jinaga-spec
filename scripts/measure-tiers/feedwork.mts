// Worker: computes productFree / bridged / agree for each accepted spec it is
// sent; the main thread times it out (measure.mts). Whether buildFeeds accepts
// a spec is decided in the main thread, so a timeout does not drop it.
import { parentPort, workerData } from "node:worker_threads";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
const portDir = workerData.portDir;
const imp = (f: string) => import(pathToFileURL(join(portDir, f)).href);
const { buildFeeds } = await imp("feed-builder.ts");
const { isProductFree, isBridged } = await imp("well-formed.ts");
const { canonFeedsOf } = await imp("canon-order.ts");
const { readKey } = await imp("established.ts");
parentPort!.on("message", ({ i, reduced }) => {
    const r: any = {};
    const feeds = buildFeeds(structuredClone(reduced));
    {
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
