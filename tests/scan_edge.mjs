// Run an edge writer on real memory. A worker must record one patch and
// the main thread must append one edge. Compare every byte of the page
// except the freed stack, including both arrays and the allocator.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { checkReceiver } from "../tools/receiver.mjs";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {function: name, signature, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const capture = name === "cg_scan_capture_edge";
const [field, stride, tag] = capture ? [43, 24, 12n] : [48, 4, 7n];
assert.equal(wasm.reserved_row_bytes, stride);
assert.equal(signature.revision, 9);
assert.equal(signature.edit_append, capture ? 1 : 3);

let code = readFileSync(join(folder, "Module.wasm"));
for (const [index, kind, key] of [[wasm.function_index, 0, "x"], [0, 3, "s"], [10, 3, "l"]]) {
  code = expose(code, index, kind, key);
}
const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
let reason;
const stop = new Error("aborted");
imports.goose.abort = (address, length) => {
  reason = Buffer.from(api.memory.buffer, address, length).toString();
  throw stop;
};
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, base, 65536);
const record = 111, header = 1024, edges = 2049, patches = 4097, frame = 60000;
const scratch = wasm.scratch_bytes ?? 0;
api.l.value = base + 65536;

const words = [-(1n << 63n), -2147483649n, -2147483648n, -1n, 0n, 1n, 2147483647n, 2147483648n, (1n << 63n) - 1n];
// Live rows, the next patch and the capacity of the patch buffer. The
// last usable row, a full buffer without rows and invalid indices occur.
const slices = [[0, 0n, 0n], [1, 0n, 1n], [3, 2n, 3n], [3, 2n, 9n], [3, 1n, 1n], [0, -1n, -1n], [1, -1n, 0n], [1, 1n, 3n]];
const count = {pushes: 0, patches: 0, full: 0, exhausted: 0, traps: 0};

function setup(worker, overflow, [len, at, cap], used, room) {
  page.fill(0xa7);
  const cursor = edges + used * stride, pool = cursor + room;
  page.writeUInt32LE(base + header, record + field);
  page.writeUInt32LE(base + edges, header);
  page.writeUInt32LE(used, header + 4);
  page.writeUInt32LE(base + pool, header + 8);
  page.writeUInt32LE(0, header + 20);
  page.writeUInt32LE(base + cursor, pool);
  page.writeUInt32LE(base + edges, pool + 8);
  page.writeUInt32LE(base + patches, record + 76);
  page.writeUInt32LE(len, record + 80);
  page.writeBigInt64LE(cap, record + 84);
  page.writeBigInt64LE(at, record + 92);
  page[record + 108] = overflow;
  page[record + 110] = worker;
  page.writeBigInt64LE(-7n - BigInt(used), record + 129);
  api.s.value = base + frame;
  return {cursor, pool};
}

const verify = () => checkReceiver({signature, wasm}, api.memory, base + record, {
  stack: base + frame, limit: api.l.value,
  addresses: {patches: base + patches, [capture ? "capture_edges" : "arena_edges"]: base + edges},
});

function same(expected, label) {
  // The frame is dead after the call. Nothing else may differ.
  page.copy(expected, frame, frame, frame + scratch);
  assert.deepEqual(page, expected, label);
}

function run(worker, overflow, slice, used, room, value) {
  const [len, at, cap] = slice;
  const {cursor, pool} = setup(worker, overflow, slice, used, room);
  const table = verify().find(t => !t.writable);
  assert.equal(table.capacity, Math.floor(room / stride));
  assert.equal(table.rows, used);
  const expected = Buffer.from(page);
  const call = () => api.x(base + record, value);
  const label = JSON.stringify({worker, overflow, slice: slice.map(String), used, room, value: String(value)});
  reason = undefined;
  if (worker && at !== cap && (at < 0n || at >= len)) {
    assert.throws(call, /aborted|unreachable/);
    count.traps++;
  } else if (!worker && room < stride) {
    assert.throws(call, error => error === stop);
    assert.equal(reason, "data region exhausted");
    count.exhausted++;
  } else {
    if (!worker) {
      if (capture) {
        page.copy(expected, cursor, record + 129, record + 137);
        expected.writeBigInt64LE(value, cursor + 8);
        expected.writeBigInt64LE(-1n, cursor + 16);
      } else {
        expected.writeInt32LE(Number(BigInt.asIntN(32, value)), cursor);
      }
      expected.writeUInt32LE(used + 1, header + 4);
      expected.writeUInt32LE(base + cursor + stride, pool);
      count.pushes++;
    } else if (at === cap) {
      expected[record + 108] = 1;
      count.full++;
    } else {
      expected.writeBigInt64LE(BigInt.asIntN(64, (value << 4n) | tag), patches + Number(at) * 8);
      expected.writeBigInt64LE(at + 1n, record + 92);
      count.patches++;
    }
    assert.equal(call(), undefined);
    assert.equal(api.s.value, base + frame);
  }
  same(expected, label);
}

for (const worker of [0, 1]) for (const overflow of [0, 1]) for (const slice of slices) {
  // Room for no row, one byte short of a row, exactly one row, and more.
  for (const used of [0, 1, 5]) for (const room of [0, stride - 1, stride, 3 * stride]) {
    for (const value of words) run(worker, overflow, slice, used, room, value);
  }
}

// Fill the array to its last row. The next call must abort unchanged.
setup(0, 0, slices[0], 0, 3 * stride);
for (let i = 0; i < 3; i++) api.x(base + record, BigInt(i));
assert.equal(verify().find(t => !t.writable).capacity, 0);
const before = Buffer.from(page);
assert.throws(() => api.x(base + record, 9n), error => error === stop);
same(before, "after the last row");

// The receiver check refuses frames that the theorem does not cover.
const bad = [
  ["overlapping patches", () => page.writeUInt32LE(base + edges, record + 76)],
  ["patches in the spare rows", () => page.writeUInt32LE(base + edges + stride, record + 76)],
  ["a gap before the next row", () => page.writeUInt32LE(base + edges + 2 * stride, edges + 3 * stride)],
  ["a wrong row count", () => page.writeUInt32LE(2, header + 4)],
];
for (const [label, change] of bad) {
  setup(0, 0, [1, 0n, 1n], 1, 2 * stride);
  verify();
  change();
  assert.throws(() => checkReceiver({signature, wasm}, api.memory, base + record,
    {stack: base + frame, limit: api.l.value}), RangeError, label);
}
assert.ok(Object.values(count).every(n => n > 0));
console.log(name, "passed", JSON.stringify(count), "and", bad.length, "bad frames");
