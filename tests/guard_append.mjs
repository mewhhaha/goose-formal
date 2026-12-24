// Compare the optimized function with an independent model of its page.
// Export the original function for this instance. No instruction is replaced.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {wasm, signature} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const [table, count] = signature.projected.observed;
const {stride, columns} = table.table;
assert.equal(stride, 35);
const module = new WebAssembly.Module(expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index));
const imports = {};
for (const {module: ns, name} of WebAssembly.Module.imports(module)) {
  (imports[ns] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, start, 65536);
const record = 64, header = 512, rows = 768, arena = 8192;

function put(buffer, at, row) {
  columns.forEach(({type, offset}, i) => {
    if (type === 1) buffer.writeUInt8(Number(row[i]), at + offset);
    else buffer.writeBigInt64LE(row[i], at + offset);
  });
}

function seed(values, n) {
  page.writeUInt32LE(start + header, record + table.offset);
  page.writeBigInt64LE(n, record + count.offset);
  page.writeUInt32LE(start + rows, header);
  page.writeUInt32LE(values.length, header + 4);
  page.writeUInt32LE(start + arena, header + 8);
  page.writeUInt32LE(0, header + 20);
  page.writeUInt32LE(start + rows + values.length * stride, arena);
  page.writeUInt32LE(start + rows, arena + 8);
  values.forEach((value, i) => put(page, rows + i * stride, value));
}

const same = (a, b) => [0, 1, 3, 4].every(i => a[i] === b[i]);

function expected(before, guard, kind) {
  const after = Buffer.from(before);
  if (kind !== "reuse" && kind !== "append") return after;
  const n = before.readBigInt64LE(record + count.offset);
  const at = Number(n);
  put(after, rows + at * stride, guard);
  if (kind === "append") {
    after.writeUInt32LE(at + 1, header + 4);
    after.writeUInt32LE(start + rows + (at + 1) * stride, arena);
  }
  after.writeBigInt64LE(n + 1n, record + count.offset);
  return after;
}

const totals = {reuse: 0, append: 0, repeated: 0, unnamed: 0, full: 0};
function run(values, n, guard) {
  page.fill(0x5b);
  seed(values, n);
  const before = Buffer.from(page);
  const [index, field, reference, array, part, slice] = guard;
  const hit = values.slice(0, Math.max(0, Number(n))).some(row => same(row, guard));
  const kind = index < 0n || (array < 0n && array !== -2n) ? "unnamed" : n >= 32n ? "full" : hit ? "repeated" :
    Number(n) === values.length ? "append" : "reuse";
  assert.equal(api.x(start + record, index, field, reference, array, part, slice), undefined);
  assert(page.equals(expected(before, guard, kind)), `unexpected effect at count=${n}, length=${values.length}, guard=${guard}`);
  totals[kind]++;
}

const max = (1n << 63n) - 1n, min = -(1n << 63n);
const row = i => [BigInt(i), BigInt(i % 3) - 1n, i & 1, i % 4 ? BigInt(i + 7) : -2n, BigInt(i * i), +(i % 5 > 2), +(i % 7 === 0)];
const seq = Array.from({length: 34}, (_, i) => row(i));
// Change one cell of a stored row at a time. The flags are not compared.
function near(base) {
  const out = [[...base.slice(0, 6), 0]];
  for (const i of [0, 1, 3, 4]) {
    for (const value of [base[i] + 1n, base[i] ^ (1n << 40n), max]) out.push(out[0].with(i, BigInt.asIntN(64, value)));
  }
  for (const i of [2, 5]) out.push(out[0].with(i, 1 - base[i]));
  return out;
}
for (let used = 0; used <= 34; used++) {
  for (const n of new Set([0, 1, 2, used >> 1, used - 1, used].filter(n => n >= 0 && n <= used))) {
    const rows = seq.slice(0, used);
    for (const at of new Set([0, n - 1, n, used - 1].filter(i => i >= 0))) {
      for (const guard of near(row(at))) run(rows, BigInt(n), guard);
    }
    for (const index of [-1n, min]) run(rows, BigInt(n), [index, 0n, 0, 3n, 4n, 1, 0]);
    for (const array of [-1n, -3n, min]) run(rows, BigInt(n), [1n, 0n, 0, array, 4n, 1, 0]);
  }
}
// The early returns do not look at the count or the length.
for (const n of [-1n, min, 33n, 1000n, max]) {
  run(seq.slice(0, 2), n, [-7n, 0n, 0, 3n, 4n, 1, 0]);
  run(seq.slice(0, 2), n, [7n, 0n, 0, -1n, 4n, 1, 0]);
}
for (const n of [32n, 33n, 1000n, max]) run(seq.slice(0, 2), n, [7n, 0n, 0, -2n, 4n, 1, 0]);
assert(Object.values(totals).every(n => n > 40), JSON.stringify(totals));
console.log("opt_add_guard_raw matched the whole page", JSON.stringify(totals));
