// Observe the optimized caller on disjoint, flat tables with spare arena space.
// Export the original functions for this instance. No instruction is replaced.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const data = readFileSync(0);
const code = expose(expose(expose(data, 1774), 1773, 0, "h"), 11, 3, "a");
const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: ns, name} of WebAssembly.Module.imports(module)) {
  (imports[ns] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, start, 65536);
const record = 64, header = 512, rows = 768, arena = 1280;
const other = 2048;

function seed(at, values, n) {
  assert(0 <= n && n <= values.length && values.length <= 33);
  page.writeUInt32LE(start + at + header, at + record + 4);
  page.writeBigInt64LE(BigInt(n), at + record + 60);
  page.writeUInt32LE(start + at + rows, at + header);
  page.writeUInt32LE(values.length, at + header + 4);
  page.writeUInt32LE(start + at + arena, at + header + 8);
  page.writeUInt32LE(start + at + rows + values.length * 8, at + arena);
  page.writeUInt32LE(start + at + rows, at + arena + 8);
  values.forEach((value, i) => page.writeBigInt64LE(value, at + rows + i * 8));
}

function expected(before, key, hit) {
  const after = Buffer.from(before);
  const n = Number(before.readBigInt64LE(record + 60));
  if (key < 0n || n >= 32 || hit) return after;
  after.writeBigInt64LE(key, rows + n * 8);
  if (n === before.readUInt32LE(header + 4)) {
    after.writeUInt32LE(n + 1, header + 4);
    after.writeUInt32LE(start + rows + (n + 1) * 8, arena);
  }
  after.writeBigInt64LE(BigInt(n + 1), record + 60);
  return after;
}

let checks = 0;
function run(values, n, key) {
  page.fill(0);
  seed(0, values, n);
  seed(other, [key], 1);
  const before = Buffer.from(page);
  const hit = values.slice(0, n).includes(key);
  assert.equal(api.h(start + record, key), Number(hit));
  assert(page.equals(before));
  const after = expected(before, key, hit);
  assert.equal(api.x(start + record, key), undefined);
  assert.equal(api.a.value, 0);
  assert(page.equals(after), `unexpected effect at active=${n}, used=${values.length}, key=${key}`);
  checks++;
}

const seq = Array.from({length: 33}, (_, i) => BigInt(i + 1));
for (const n of [0, 1, 3, 31, 32]) {
  for (const used of [n, n + 1]) {
    for (const key of [-1n, 0n, 1n, BigInt(n), BigInt(n + 1), (1n << 63n) - 1n]) {
      run(seq.slice(0, used), n, key);
    }
  }
}

run([1n, 9n, 3n], 1, 1n << 53n);

// Faulty observations of ordinary valid states, compared with real calls.
// The other table contains 9. The active prefix does not, but its tail does.
page.fill(0);
seed(0, [1n, 9n, 3n], 1);
seed(other, [9n], 1);
const before = Buffer.from(page);
const wrong = api.h(start + other + record, 9n);
const stale = api.h(start + record, 9n);
assert.equal(wrong, 1);
assert.equal(stale, 0);
assert(page.equals(before));
api.x(start + record, 9n);
assert(page.equals(expected(before, 9n, false)));
assert(!page.equals(expected(before, 9n, wrong)), "wrong table went undetected");

const updated = Buffer.from(page);
assert.equal(api.h(start + record, 9n), 1);
api.x(start + record, 9n);
assert(page.equals(updated));
assert(!page.equals(expected(updated, 9n, stale)), "stale miss went undetected");
const early = Buffer.from(updated);
early.writeBigInt64LE(9n, rows + 2 * 8);
assert(!page.equals(early), "write before duplicate return went undetected");
console.log(`${checks} independent calls and a two-call sequence passed. Rejected three incorrect effects.`);
