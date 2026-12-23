// Compare the optimized walk with an independent reading of its source.
// The whole memory is compared, so a lost, extra or misplaced mark fails.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

import { expose } from "./expose.mjs";
import { checkReceiver } from "../tools/receiver.mjs";

const folder = process.argv[2];
const {function: name, signature, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const module = new WebAssembly.Module(expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index));
const imports = {};
for (const {module: from, name: item, kind} of WebAssembly.Module.imports(module)) {
  assert.equal(kind, "function");
  (imports[from] ??= {})[item] = () => { throw Error("unexpected import call"); };
}
const {exports} = new WebAssembly.Instance(module, imports);
const {memory, x: call} = exports;
const bytes = Buffer.from(memory.buffer);
const p = 131, n = 301, t = 341;
const types = bytes.length - 5 * 16, nodes = types - 5 * 16;

function header(at, data, count) {
  bytes.writeUInt32LE(data, at);
  bytes.writeUInt32LE(count, at + 4);
  bytes.writeUInt32LE(0, at + 20);
}

// Links and widths of the rows. Return the answer and the marked rows,
// or null when a missing row makes the call trap.
function walk(links, widths, id) {
  const row = i => i >= 0n && i < BigInt(widths.length);
  if (name === "put") return row(id) ? (widths[id] = 9n, [undefined]) : null;
  if (name === "mark") {
    if (!row(id)) return null;
    const old = widths[id];
    widths[id] = 1n;
    return [Number(old === 1n)];
  }
  for (let i = id; i >= 0n; i = links[i]) {
    if (!row(i)) return null;
    const old = widths[i];
    widths[i] = 1n;
    if (old === 1n) return [0];
    if (i >= BigInt(links.length)) return null;
  }
  return [1];
}

const chains = [
  [[1n, 2n, -1n], [5n, 6n, 7n]],
  [[1n, 2n, 3n, 4n, -1n], [0n, 2n, 1n, 4n, 5n]],
  [[0n], [3n]],                                    // the first mark ends a self-link
  [[1n, 2n, 0n], [0n, 0n, 0n]],                    // and any longer cycle
  [[3n, -1n, 0n, -(1n << 63n)], [2n, 1n, 1n << 32n, 0n, 6n]],
  [[1n, 2n, -1n], [5n, 6n]],                       // the last type row is missing
  [[4n, 1n << 32n], [5n, 6n, 7n]],                 // links outside both tables
  [[2n], [5n, 6n, 7n]],                            // a type row without a node row
  [[], []],
];
let total = 0, faults = 0;
for (const [links, widths] of chains) {
  for (const id of [-1n, -(1n << 63n), 0n, 1n, 2n, 3n, 4n, 1n << 32n]) {
    bytes.fill(0x67, nodes);
    bytes.writeUInt32LE(n, p);
    bytes.writeUInt32LE(t, p + 4);
    header(n, nodes, links.length);
    header(t, types, widths.length);
    links.forEach((v, i) => bytes.writeBigInt64LE(v, nodes + 16 * i + 8));
    widths.forEach((v, i) => bytes.writeBigInt64LE(v, types + 16 * i + 8));
    checkReceiver({signature, wasm}, memory, p);
    const expected = Buffer.from(bytes);
    const after = [...widths];
    const result = walk(links, after, id);
    // Marks made before a trap stay in memory.
    after.forEach((v, i) => expected.writeBigInt64LE(v, types + 16 * i + 8));
    const run = () => call(p, id, ...(name === "put" ? [9n] : []));
    if (result === null) {
      assert.throws(run, /unreachable|unexpected import call/);
      faults++;
    } else {
      assert.equal(run(), result[0]);
      total++;
    }
    assert(bytes.equals(expected), `${name} id=${id} links=${links} widths=${widths}`);
  }
}
assert(total > 0 && faults > 0);
console.log(name, "passed", total, "returns and", faults, "faults with every row compared");
