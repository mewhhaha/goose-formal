// Compare the real body with four sequential reads and writes. Overlap
// is a raw Wasm stress case, independent of the source borrowing rules.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { expose } from "./expose.mjs";

const proof = JSON.parse(readFileSync(process.argv[2]));
const bytes = readFileSync(process.argv[3]);
assert.equal(createHash("sha256").update(bytes).digest("hex"), proof.wasm_sha256);
const code = expose(expose(bytes, proof.body.function_index), 11, 3, "a");
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
assert.equal(api.a.value, 0);
const p = api.memory.grow(1) * 65536;
const mem = Buffer.from(api.memory.buffer, p, 65536);
let runs = 0;
for (const rows of [8192, 16385, 65536-60*8]) for (const i of [0,1,7]) {
  const dst = rows + 60*i + 24;
  for (const delta of [null, -45, -19, -16, -14, -12, -9, 0]) {
    const src = delta === null ? 6101 : dst + delta;
    if (src+94 > mem.length) continue;
    for (let j = 0; j < mem.length; j++) mem[j] = (j*23 ^ (j>>3) ^ runs) & 255;
    mem.fill(0,1096,1096+24);
    mem.writeUInt32LE(p+rows,1096);
    mem.writeUInt32LE(8,1100);
    const expected = Buffer.from(mem);
    for (const [k,off] of [45,16,20,12].entries()) {
      expected.writeUInt32LE(expected.readUInt32LE(src+off),dst+4*k);
    }
    api.x(p,BigInt(i),p+src);
    assert.deepEqual(mem,expected);
    runs++;
  }
}
console.log("Passed " + runs + " whole-page comparisons for life_summary_seen.");
