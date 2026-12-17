// Invoke the compiler's own Wasm with unaligned endpoints, disjoint
// storage and poisoned bytes on both sides of every writable region.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {function: name, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const parser = name === "parse_link";
assert.ok(parser || name === "check_list_push");
let bytes = readFileSync(join(folder, "Module.wasm"));
for (const [index, kind, key] of [[wasm.function_index, 0, "x"], [0, 3, "s"], [10, 3, "l"], [11, 3, "a"]]) {
  bytes = expose(bytes, index, kind, key);
}
const module = new WebAssembly.Module(bytes);
const imports = {};
for (const {module: namespace, name: item} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[item] = () => { throw Error(item); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, base, 65536);
const owner = 31, frame = 60000, data = 8195, head = 5137;
const tail = parser ? 4723 : head + 8;
const example = process.argv[3] === "--example";
const stride = parser ? (example ? 32 : 64) : 16;
const header = parser ? 3073 : owner + (example ? 8 : 1080);
const min = -(1n << 63n), max = (1n << 63n) - 1n;
api.l.value = base + 65536;
let trials = 0;

function test(size, first, last, value, count = 0n, extra = 0) {
  const end = data + stride * size, pool = end + stride + extra;
  api.s.value = base + frame;
  api.a.value = 0;
  page.fill(0xb7);
  page.fill(0, header, header + 24);
  page.fill(0, pool, pool + 16);
  if (parser) page.writeUInt32LE(base + header, owner + (example ? 8 : 16));
  page.writeUInt32LE(base + data, header);
  page.writeUInt32LE(size, header + 4);
  page.writeUInt32LE(base + pool, header + 8);
  page.writeUInt32LE(base + end, pool);
  page.writeUInt32LE(base + data, pool + 8);
  for (let i = data; i < pool; ++i) page[i] = (i * 13 + 19) & 255;
  page.writeBigInt64LE(first, head);
  page.writeBigInt64LE(last, tail);
  if (!parser) page.writeBigInt64LE(count, head + 16);

  const expected = Buffer.from(page);
  if (parser) {
    if (value >= 0n) {
      if (first < 0n) expected.writeBigInt64LE(value, head);
      else expected.writeInt32LE(Number(value), data + stride * Number(last) + (example ? 24 : 32));
      expected.writeBigInt64LE(value, tail);
    }
    assert.equal(api.x(base + owner, base + head, base + tail, value), undefined);
  } else {
    const id = BigInt(size);
    expected.writeBigInt64LE(value, end);
    expected.writeBigInt64LE(-1n, end + 8);
    expected.writeUInt32LE(size + 1, header + 4);
    expected.writeUInt32LE(base + end + stride, pool);
    if (last < 0n) expected.writeBigInt64LE(id, head);
    else expected.writeBigInt64LE(id, data + stride * Number(last) + 8);
    expected.writeBigInt64LE(id, tail);
    expected.writeBigInt64LE(count + 1n, head + 16);
    assert.equal(api.x(base + owner, base + head, value), undefined);
  }
  assert.equal(api.s.value, base + frame);
  assert.equal(api.a.value, 0);
  expected.set(page.subarray(frame, frame + (wasm.scratch_bytes ?? 0)), frame);
  const mismatch = page.findIndex((byte, i) => byte !== expected[i]);
  assert.equal(mismatch, -1, [name, size, first, last, value, count, extra, "wrong offset", mismatch].join(" "));
  ++trials;
}

if (parser) {
  for (const value of [min, -1n, 0n, 2147483647n, max]) {
    // Invalid tails and large values are harmless on the early return
    // and initial insertion paths, where no signed i32 cast is made.
    test(0, min, max, value);
    test(4, -1n, -1n, value);
    if (value < 0n) test(0, 1n, max, value);
    if (value <= 2147483647n) {
      for (const i of [0n, 2n, 4n]) test(5, 1n, i, value);
    }
  }
} else {
  for (const v of [min, -1n, 0n, max]) {
    for (const spare of [0, 31]) {
      test(0, -1n, -1n, v, 0n, spare);
      test(3, max, min, v, min, spare);
      for (const i of [0n, 2n, 4n]) test(5, -1n, i, v, max - 1n, spare);
    }
  }
}
console.log(name, "passed", trials, "complete memory comparisons");
