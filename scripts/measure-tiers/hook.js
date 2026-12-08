// Jest setupFilesAfterEnv hook: records every Specification object that jinaga.js
// creates while its own test suite runs. Three capture points:
//   - SpecificationOf construction (fluent model API: given().match()/select())
//   - SpecificationParser.parseSpecification (text: queries, rules, purge conditions)
//   - buildFeeds (catches literal Specification objects handed straight to the builder)
const fs = require("fs");
const path = require("path");
const root = process.env.JINAGA_JS;
const out = process.env.CAPTURE_OUT;
const model = require(path.join(root, "src/specification/model"));
const parser = require(path.join(root, "src/specification/specification-parser"));
const fb = require(path.join(root, "src/specification/feed-builder"));
function record(via, spec) {
  let test = "", name = "";
  try { const st = expect.getState(); test = path.relative(root, st.testPath || ""); name = st.currentTestName || ""; } catch {}
  try { fs.appendFileSync(out, JSON.stringify({ via, test, name, spec }) + "\n"); } catch {}
}
Object.defineProperty(model.SpecificationOf.prototype, "specification", {
  configurable: true,
  set(v) { record("model", v); Object.defineProperty(this, "specification", { value: v, writable: true, enumerable: true, configurable: true }); }
});
const orig = parser.SpecificationParser.prototype.parseSpecification;
parser.SpecificationParser.prototype.parseSpecification = function () { const s = orig.call(this); record("parser", s); return s; };
const ob = fb.buildFeeds;
try { fb.buildFeeds = function (s) { record("buildFeeds", s); return ob.apply(this, arguments); }; } catch (e) {}
