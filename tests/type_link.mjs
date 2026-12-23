// Run type_link on real memory. Every bucket chain must hold its rows in
// ascending order, whatever the order in which they were linked. Compare
// every byte of the page, including both arrays and their headers.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { checkReceiver } from "../tools/receiver.mjs";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {signature, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
assert.deepEqual(signature.rewrites, [16, 17]);

const code = expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index, 0, "x");
const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
const stop = new Error("aborted");
imports.goose.abort = () => { throw stop; };
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, base, 65536);
const record = 111, heads = 1024, tails = 1056, buckets = 4097, links = 8193;
const count = {empty: 0, last: 0, front: 0, middle: 0, traps: 0};

function setup(bucketRows, linkRows) {
  page.fill(0xa7);
  for (const [field, header, data, rows] of [[68, heads, buckets, bucketRows], [72, tails, links, linkRows]]) {
    page.writeUInt32LE(base + header, record + field);
    page.writeUInt32LE(base + data, header);
    page.writeUInt32LE(rows.length, header + 4);
    page.writeUInt32LE(0, header + 20);
    rows.forEach(([x, y], i) => {
      page.writeBigInt64LE(BigInt.asIntN(64, x), data + 16 * i);
      page.writeBigInt64LE(BigInt.asIntN(64, y), data + 16 * i + 8);
    });
  }
  const tables = checkReceiver({signature, wasm}, api.memory, base + record, {
    stack: base + 60000, limit: base + 65536, addresses: {type_buckets: base + buckets, type_links: base + links},
  });
  assert.deepEqual(tables.map(t => [t.name, t.rows, t.writable]),
                   [["type_buckets", bucketRows.length, true], ["type_links", linkRows.length, true]]);
}

// The same insertion, written from the documented behavior.
function link(a, b, id) {
  const k = Number(BigInt.asUintN(64, b[id][1]) & BigInt(a.length - 1));
  const chain = [];
  if (a[k][1] >= 0n) for (let at = a[k][0]; at >= 0n; at = b[Number(at)][0]) chain.push(Number(at));
  assert(!chain.includes(id));
  const at = chain.findIndex(x => x > id);
  count[!chain.length ? "empty" : at < 0 ? "last" : at === 0 ? "front" : "middle"]++;
  chain.splice(at < 0 ? chain.length : at, 0, id);
  a[k] = [BigInt(chain[0]), BigInt(chain.at(-1))];
  chain.forEach((x, i) => { b[x][0] = i + 1 < chain.length ? BigInt(chain[i + 1]) : -1n; });
}

function run(a, b, id) {
  setup(a, b);
  link(a, b, id);
  const expected = Buffer.from(page);
  a.forEach((row, i) => row.forEach((x, j) => expected.writeBigInt64LE(x, buckets + 16 * i + 8 * j)));
  b.forEach((row, i) => row.forEach((x, j) => expected.writeBigInt64LE(BigInt.asIntN(64, x), links + 16 * i + 8 * j)));
  assert.equal(api.x(base + record, BigInt(id)), undefined);
  assert.deepEqual(page, expected);
}

function orders(xs) {
  return xs.length ? xs.flatMap(x => orders(xs.filter(y => y !== x)).map(rest => [x, ...rest])) : [[]];
}

// All insertion orders of five rows, with every row in one bucket, with
// collisions and with separate buckets. The high hash bits are ignored.
const hashes = [
  [0n, 0n, 0n, 0n, 0n], [0n, 1n, 2n, 3n, 4n], [3n, 3n, 1n, 3n, 1n],
  [-1n, 7n, 1n << 63n, (1n << 63n) - 1n, 8n],
];
for (const size of [1, 2, 4, 16]) {
  for (const hash of hashes) {
    for (const order of orders([0, 1, 2, 3, 4])) {
      const a = Array.from({length: size}, () => [-1n, -1n]);
      // An unlinked row may hold any stale link.
      const b = hash.map(h => [77n, h]);
      for (const id of order) run(a, b, id);
    }
  }
}

function trap(a, b, id, unchanged) {
  setup(a, b);
  const expected = Buffer.from(page);
  assert.throws(() => api.x(base + record, id), error => error === stop);
  if (unchanged) assert.deepEqual(page, expected);
  count.traps++;
}
const free = () => [[-1n, 0n], [-1n, 1n], [-1n, 2n]];
for (const id of [-1n, 3n, 1n << 32n, -(1n << 63n)]) trap([[-1n, -1n]], free(), id, true);
trap([], free(), 1n);
assert(Object.values(count).every(n => n > 0));

// The host check refuses tables that share memory or have a pool.
const bad = [
  ["shared header", () => page.writeUInt32LE(base + heads, record + 72)],
  ["overlapping rows", () => page.writeUInt32LE(base + links + 32, heads)],
  ["rows in the record", () => page.writeUInt32LE(base + record + 8, tails)],
  ["header in the rows", () => page.writeUInt32LE(base + heads + 8, tails)],
  ["pool", () => page.writeUInt32LE(1, tails + 20)],
];
for (const [label, change] of bad) {
  setup([[-1n, -1n]], free());
  change();
  assert.throws(() => checkReceiver({signature, wasm}, api.memory, base + record, {
    stack: base + 60000, limit: base + 65536,
  }), RangeError, label);
}
console.log("Compared type_link", JSON.stringify(count));
