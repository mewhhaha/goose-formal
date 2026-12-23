// Compare the optimized caller with an independent model of its page.
// Export the original functions for this instance. No instruction is replaced.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {wasm, signature} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const search = Number(process.argv[3]);
const [table, count] = signature.projected.observed;
const data = readFileSync(join(folder, "Module.wasm"));
const module = new WebAssembly.Module(expose(expose(data, wasm.function_index), search, 0, "h"));
const imports = {};
for (const {module: ns, name} of WebAssembly.Module.imports(module)) {
  (imports[ns] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, start, 65536);
const record = 64, header = 512, rows = 768, arena = 1280, other = 2048;

function seed(at, values, n) {
  page.writeUInt32LE(start + at + header, at + record + table.offset);
  page.writeBigInt64LE(n, at + record + count.offset);
  page.writeUInt32LE(start + at + rows, at + header);
  page.writeUInt32LE(values.length, at + header + 4);
  page.writeUInt32LE(start + at + arena, at + header + 8);
  page.writeUInt32LE(0, at + header + 20);
  page.writeUInt32LE(start + at + rows + values.length * 8, at + arena);
  page.writeUInt32LE(start + at + rows, at + arena + 8);
  values.forEach((value, i) => page.writeBigInt64LE(value, at + rows + i * 8));
}

function expected(before, key, hit) {
  const after = Buffer.from(before);
  const n = before.readBigInt64LE(record + count.offset);
  if (key < 0n || n >= 32n || hit) return after;
  const at = Number(n);
  after.writeBigInt64LE(key, rows + at * 8);
  if (at === before.readUInt32LE(header + 4)) {
    after.writeUInt32LE(at + 1, header + 4);
    after.writeUInt32LE(start + rows + (at + 1) * 8, arena);
  }
  after.writeBigInt64LE(n + 1n, record + count.offset);
  return after;
}

const totals = {reuse: 0, append: 0, repeated: 0, negative: 0, full: 0};
function run(values, n, key) {
  page.fill(0x5b);
  seed(0, values, n);
  seed(other, [key], 1n);
  const before = Buffer.from(page);
  const hit = values.slice(0, Math.max(0, Number(n))).includes(key);
  const after = expected(before, key, hit);
  assert.equal(api.x(start + record, key), undefined);
  assert(page.equals(after), `unexpected effect at count=${n}, length=${values.length}, key=${key}`);
  const kind = key < 0n ? "negative" : n >= 32n ? "full" : hit ? "repeated" :
    Number(n) === values.length ? "append" : "reuse";
  totals[kind]++;
}

const seq = Array.from({length: 34}, (_, i) => BigInt(i + 1));
const top = (1n << 63n) - 1n;
for (let used = 0; used <= 34; used++) {
  for (let n = 0; n <= used; n++) {
    for (const key of [-1n, -(1n << 63n), 0n, 1n, BigInt(n), BigInt(n + 1), BigInt(used), 1n << 53n, top]) {
      run(seq.slice(0, used), BigInt(n), key);
    }
  }
}
// The early returns do not look at the count or the length.
for (const n of [-1n, -(1n << 63n), 33n, 1000n, top]) run([1n, 2n], n, -7n);
for (const n of [32n, 33n, 1000n, top]) run([1n, 2n], n, 7n);
assert(Object.values(totals).every(n => n > 40), JSON.stringify(totals));

// The active prefix lacks 9. Its spare rows and the other table hold it.
page.fill(0x5b);
seed(0, [1n, 9n, 3n], 1n);
seed(other, [9n], 1n);
const before = Buffer.from(page);
const wrong = api.h(start + other + record, 9n), stale = api.h(start + record, 9n);
assert.deepEqual([wrong, stale], [1, 0]);
assert(page.equals(before), "the search wrote to memory");
api.x(start + record, 9n);
assert(page.equals(expected(before, 9n, false)));
assert(!page.equals(expected(before, 9n, wrong)), "an answer from the other table went unnoticed");
const updated = Buffer.from(page);
assert.equal(api.h(start + record, 9n), 1);
api.x(start + record, 9n);
assert(page.equals(updated));
assert(!page.equals(expected(updated, 9n, stale)), "an answer from before the write went unnoticed");
console.log("opt_add_nonneg matched the whole page", JSON.stringify(totals));
