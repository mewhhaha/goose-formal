// Exercise all ten binary inputs independently of the three counters.
// Keep the odd record address, unused fields and adjacent bytes visible.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {function: name, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
assert.equal(name, "cg_ws_pack_hflags");
let bytes = readFileSync(join(folder, "Module.wasm"));
for (const [index, kind, key] of [[wasm.function_index, 0, "x"], [0, 3, "s"], [11, 3, "a"]]) {
  bytes = expose(bytes, index, kind, key);
}
const module = new WebAssembly.Module(bytes);
const imports = {};
for (const {module: namespace, name: item} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[item] = () => { throw Error(item); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const frame = base + 60000, offset = 31;
api.s.value = frame;
api.a.value = 0;
const page = Buffer.from(api.memory.buffer, base, 65536).fill(0xb7);
const expected = Buffer.from(page);
const record = expected.subarray(offset, offset + 43);
const counters = [0n, 1n, 2n, 3n, (1n << 63n) - 1n];
const capped = x => Math.min(2, Number(x));
let trials = 0;
for (const raw of counters) for (const indexes of counters) for (const mutations of counters) {
  record.writeBigInt64LE(raw, 11);
  record.writeBigInt64LE(indexes, 27);
  record.writeBigInt64LE(mutations, 35);
  const fields = capped(raw) * 16 + capped(indexes) * 64 + capped(mutations) * 256;
  for (let bits = 0; bits < 1024; ++bits) {
    const bit = i => (bits >>> i) & 1;
    record[0] = bit(0);
    record[1] = bit(1);
    record.writeBigInt64LE(BigInt(bits >>> 2 & 3) - (BigInt(bit(9)) << 63n), 3);
    record.copy(page, offset);
    const actual = api.x(base + offset, bit(5), bit(4), bit(9), bit(6), bit(7), bit(8));
    assert.equal(actual, (bits & 15) + fields + (bits >>> 4) * 1024);
    assert.equal(api.s.value, frame);
    assert.deepEqual(page.subarray(offset, offset + 43), record);
    ++trials;
  }
  assert.deepEqual(page, expected);
}
assert.equal(api.a.value, 0);
console.log(name, trials, "optimized Wasm results, record and stack checked");
