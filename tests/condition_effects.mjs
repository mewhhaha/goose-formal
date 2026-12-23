// Compare the optimized condition with an independent reading of its source.
// The whole memory is compared, so a lost, extra or misplaced write fails.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const module = new WebAssembly.Module(expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index));
const imports = {};
for (const {module: from, name, kind} of WebAssembly.Module.imports(module)) {
  assert.equal(kind, "function");
  (imports[from] ??= {})[name] = () => { throw Error("unexpected import call"); };
}
const {memory, x: call} = new WebAssembly.Instance(module, imports).exports;
const bytes = Buffer.from(memory.buffer);
const p = 131, b = 200, t = 341, types = bytes.length - 5 * 16;
const tables = [
  [[0n, 7n]], [[0n, 1n]],                         // a link to the same row
  [[2n, 5n], [1n, 1n], [0n, 0n]],
  [[1n, 1n], [2n, 1n], [9n, 1n]],                 // the last link leaves the table
  [[-1n, 1n], [1n << 32n, 1n], [1n, 1n << 32n]],
  [[4n, 0n], [3n, 1n], [2n, 2n], [1n, 3n], [0n, 4n]],
  [],
];
let total = 0, faults = 0;
for (const rows of tables) {
  for (const id of [-1n, 0n, 1n, 2n, 4n, 5n, 1n << 32n]) {
    bytes.fill(0x67, bytes.length - 128);
    bytes.writeUInt32LE(t, p + 4);
    bytes.writeUInt32LE(types, t);
    bytes.writeUInt32LE(rows.length, t + 4);
    bytes.writeUInt32LE(0, t + 20);
    bytes.writeBigInt64LE(55n, b);
    bytes.writeBigInt64LE(66n, b + 8);
    rows.forEach(([key, width], i) => {
      bytes.writeBigInt64LE(key, types + 16 * i);
      bytes.writeBigInt64LE(width, types + 16 * i + 8);
    });
    const expected = Buffer.from(bytes);
    const inside = i => i >= 0n && i < BigInt(rows.length);
    const key = inside(id) ? rows[id][0] : -1n;
    if (inside(id) && inside(key)) {
      const widths = rows.map(r => r[1]);
      const hit = widths[key] === 1n;
      widths[key] = 1n;
      expected.writeBigInt64LE(1n, types + 16 * Number(key) + 8);
      if (hit) expected.writeBigInt64LE(1n, b + 8);
      else expected.writeBigInt64LE(widths[id], b);
      call(p, b, id);
      total++;
    } else {
      assert.throws(() => call(p, b, id), /unreachable|unexpected import call/);
      faults++;
    }
    assert(bytes.equals(expected), `id=${id} rows=${rows.join(" ")}`);
  }
}
assert(total > 0 && faults > 0);
console.log("enter passed", total, "returns and", faults, "faults with every byte compared");
