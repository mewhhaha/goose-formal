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
assert.equal(stride, 36);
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

// The marks for slices are not compared. An unordered relation also
// matches the same arrays in the other order.
const pairs = (a, [w, x, y, z]) => a[0] === w && a[1] === x && a[3] === y && a[4] === z;
const same = (a, b) => a[6] === b[6] && a[7] === b[7] &&
  (pairs(a, [b[0], b[1], b[3], b[4]]) || (!b[6] && pairs(a, [b[3], b[4], b[0], b[1]])));

function expected(before, relation, kind) {
  const after = Buffer.from(before);
  if (kind !== "reuse" && kind !== "append") return after;
  const n = before.readBigInt64LE(record + count.offset);
  const at = Number(n);
  put(after, rows + at * stride, relation);
  if (kind === "append") {
    after.writeUInt32LE(at + 1, header + 4);
    after.writeUInt32LE(start + rows + (at + 1) * stride, arena);
  }
  after.writeBigInt64LE(n + 1n, record + count.offset);
  return after;
}

const totals = {reuse: 0, append: 0, repeated: 0, void: 0, full: 0};
function run(values, n, relation) {
  page.fill(0x5b);
  seed(values, n);
  const before = Buffer.from(page);
  const [a, f, , b, g] = relation;
  const hit = () => values.slice(0, Math.max(0, Number(n))).some(row => same(row, relation));
  const kind = a < 0n || b < 0n || (a === b && f === g) ? "void" : hit() ? "repeated" : n >= 8n ? "full" :
    Number(n) === values.length ? "append" : "reuse";
  assert.equal(api.x(start + record, ...relation), undefined);
  assert(page.equals(expected(before, relation, kind)), `unexpected effect at count=${n}, length=${values.length}, relation=${relation}`);
  totals[kind]++;
}

const max = (1n << 63n) - 1n, min = -(1n << 63n);
const row = i => [BigInt(i), BigInt(i % 3) - 1n, i & 1, BigInt(i + 7), BigInt(i * i), +(i % 5 > 2), +(i % 3 === 0), +(i % 4 === 1)];
const seq = Array.from({length: 10}, (_, i) => row(i));
// Change one cell of a stored row at a time, and turn the pair round.
function near(base) {
  const turned = [base[3], base[4], base[5], base[0], base[1], base[2], base[6], base[7]];
  const out = [base, turned];
  for (const start of [base, turned]) {
    for (const i of [0, 1, 3, 4]) {
      for (const value of [start[i] + 1n, start[i] ^ (1n << 40n), max]) out.push(start.with(i, BigInt.asIntN(64, value)));
    }
    for (const i of [2, 5, 6, 7]) out.push(start.with(i, 1 - start[i]));
  }
  return out;
}
for (let used = 0; used <= 10; used++) {
  for (let n = 0; n <= used; n++) {
    const rows = seq.slice(0, used);
    for (let at = 0; at < used; at++) for (const relation of near(row(at))) run(rows, BigInt(n), relation);
    for (const a of [-1n, min]) {
      run(rows, BigInt(n), [a, 0n, 0, 3n, 4n, 1, 0, 0]);
      run(rows, BigInt(n), [3n, 0n, 0, a, 4n, 1, 1, 0]);
    }
    run(rows, BigInt(n), [3n, 4n, 0, 3n, 4n, 1, 0, 0]);
  }
}
// A void relation does not look at the count or the length.
for (const n of [-1n, min, 9n, 1000n, max]) {
  run(seq.slice(0, 2), n, [-7n, 0n, 0, 3n, 4n, 1, 0, 1]);
  run(seq.slice(0, 2), n, [7n, 0n, 0, -1n, 4n, 1, 1, 0]);
  run(seq.slice(0, 2), n, [7n, 5n, 0, 7n, 5n, 1, 1, 0]);
}
assert(Object.values(totals).every(n => n > 40), JSON.stringify(totals));
console.log("opt_add_len_eq_raw matched the whole page", JSON.stringify(totals));
