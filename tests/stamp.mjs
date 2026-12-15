// Test the real compiler routine. The overlap cases exercise raw Wasm
// address behavior and do not assert that Goose would permit each alias.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { createHash } from "node:crypto";
import { expose } from "./expose.mjs";

const path = process.argv[2];
const report = JSON.parse(readFileSync(path));
const stamp = JSON.parse(readFileSync(report.stamp));
const bytes = readFileSync(join(dirname(path),"Module.wasm"));
assert.equal(createHash("sha256").update(bytes).digest("hex"), stamp.wasm_sha256);
const code = expose(expose(bytes,stamp.body.function_index),11,3,"a");
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
assert.equal(api.a.value,0);
const p = api.memory.grow(1)*65536;
const mem = Buffer.from(api.memory.buffer,p,65536);
let runs = 0;
for (const i of [0,1,7]) for (const j of [0,1,3]) {
  const frames = 10001, value = frames + 704*j + 278;
  for (const dst of [8193+8*i, value, value+3, 1040, 2592]) {
    for (const [hi,lo] of [[1n,0n],[0x7fffffffn,0xffffffffn],[33n,45n]]) {
      mem.fill(0x67);
      for (const [at,ptr,len] of [[1168,dst-8*i,8],[256,frames,4]]) {
        mem.fill(0,at,at+24);
        mem.writeUInt32LE(p+ptr,at);
        mem.writeUInt32LE(len,at+4);
      }
      mem.writeBigUInt64LE(BigInt(j),2592);
      mem.writeBigUInt64LE(hi,value);
      mem.writeBigUInt64LE(lo,1040);
      const expected = Buffer.from(mem);
      expected.writeBigUInt64LE((hi << 32n) | lo,dst);
      api.x(p,BigInt(i));
      assert.deepEqual(mem,expected);
      runs++;
    }
  }
}
console.log("Passed " + runs + " whole-page comparisons for life_leaf_stamp.");
