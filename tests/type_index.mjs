// Run type_index_sync on real memory. Compare every byte of the pages with
// the documented update: the record, all headers, rows and pools. With the
// folder of type_find, look up a type behind each update as well.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { checkReceiver } from "../tools/receiver.mjs";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {signature, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
assert.deepEqual(signature.rebuild, {table: 16, rows: 17, count: 18, extent: 5});

let code = expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index, 0, "x");
for (const [i, name] of [[0, "s"], [10, "l"], [11, "a"]]) code = expose(code, i, 3, name);
const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
const find = signature.results.length === 1;
const stop = new Error("aborted");
imports.goose.abort = () => { throw stop; };
const api = new WebAssembly.Instance(module, imports).exports;
const pages = 16;
const base = api.memory.grow(pages) * 65536;
const page = Buffer.from(api.memory.buffer, base, pages * 65536);
const record = 111, heads = 1024, tails = 1056, rows = 1088, types = 4097, links = 300001, buckets = 400003;
const frame = base + 1000000 & ~15;
api.s.value = frame;
api.l.value = frame + 4096;
let runs = 0;
const count = {unchanged: 0, rebuilt: 0, extended: 0, collisions: 0, traps: 0};

const u64 = x => BigInt.asUintN(64, x);
function hash([kind, element, length, declaration, flags]) {
  let h = 1469598103934665603n;
  for (const x of [kind, element, length, flags, kind === 5n ? -1n : declaration]) {
    h = u64((h ^ u64(x)) * 1099511628211n);
    h ^= h >> 29n;
  }
  return h >> 1n;
}

const capacity = n => { let size = 1024; while (size < 2 * n) size *= 2; return size; };
const slot = (h, size) => Number(BigInt.asUintN(64, h) & BigInt(size - 1));

// The chains of the first n rows, written down bucket by bucket.
function chained(size, b, n) {
  const members = Array.from({length: size}, () => []);
  for (let i = 0; i < n; i++) members[slot(b[i][1], size)].push(BigInt(i));
  const next = b.map(([x, h]) => [x, h]);
  for (const chain of members) chain.forEach((i, k) => { next[Number(i)][0] = chain[k + 1] ?? -1n; });
  return [members.map(chain => [chain[0] ?? -1n, chain.at(-1) ?? -1n]), next];
}

function table(header, data, pool, payload, stride, spare) {
  page.writeUInt32LE(base + data, header);
  page.writeUInt32LE(payload.length, header + 4);
  page.writeUInt32LE(base + pool, header + 8);
  page.writeUInt32LE(0, header + 20);
  page.writeUInt32LE(base + data + payload.length * stride, pool);
  page.writeUInt32LE(base + data, pool + 8);
  assert(data + (payload.length + spare) * stride <= pool);
}

function write(t, a, b) {
  t.forEach(([kind, element, length, declaration, flags], i) => {
    [[0, kind], [8, element], [16, length], [24, declaration], [40, flags]].forEach(([at, x]) =>
      page.writeBigInt64LE(BigInt.asIntN(64, x), types + 180 * i + at));
  });
  for (const [data, xs] of [[buckets, a], [links, b]]) {
    xs.forEach((row, i) => row.forEach((x, j) => page.writeBigInt64LE(BigInt.asIntN(64, x), data + 16 * i + 8 * j)));
  }
}

// At least as many rows as each array has at any time.
const lengths = (t, a, b) => ({type_buckets: Math.max(capacity(t.length), a.length), type_links: Math.max(t.length, b.length)});

function setup(t, a, b, n) {
  page.fill(0xa7);
  const size = Math.max(capacity(t.length), a.length);
  const last = [links + 16 * Math.max(t.length, b.length), buckets + 16 * size];
  page.writeUInt32LE(base + rows, record + 20);
  page.writeUInt32LE(base + heads, record + 68);
  page.writeUInt32LE(base + tails, record + 72);
  page.writeBigInt64LE(BigInt(n), record + 76);
  page.writeUInt32LE(base + types, rows);
  page.writeUInt32LE(t.length, rows + 4);
  page.writeUInt32LE(0, rows + 20);
  table(tails, links, last[0], b, 16, t.length - b.length);
  table(heads, buckets, last[1], a, 16, size - a.length);
  write(t, a, b);
  checkReceiver({signature, wasm}, api.memory, base + record, {
    stack: frame, limit: frame + 4096,
    addresses: {types: base + types, type_buckets: base + buckets, type_links: base + links},
    lengths: lengths(t, a, b),
  });
  return last;
}

// The arguments behind the record, for a type that is present or absent.
const wanted = (t, i) => {
  const [kind, element, length, declaration, flags] = i % 3 && t.length ? t[i % t.length] : type(9999 + i);
  return [kind, element, length, declaration, flags].map(x => BigInt.asIntN(64, x));
};
const call = ([kind, element, length, declaration, flags]) =>
  find ? api.x(base + record, kind, element, length, flags, declaration) : api.x(base + record);

function run(t, a, b, n) {
  const key = wanted(t, runs++);
  const pools = setup(t, a, b, n);
  const expected = Buffer.from(page);
  if (n !== t.length) {
    const rebuild = a.length < t.length;
    const size = rebuild ? capacity(t.length) : a.length;
    count[rebuild ? "rebuilt" : "extended"]++;
    [a, b] = chained(size, [...b, ...t.slice(n).map(x => [-1n, hash(x)])], t.length);
    count.collisions += a.filter(([x, y]) => x !== y).length;
    assert(size >= t.length);
  } else count.unchanged++;
  const actual = Buffer.from(page);
  page.set(expected);
  if (n !== t.length) {
    write(t, a, b);
    page.writeUInt32LE(a.length, heads + 4);
    page.writeUInt32LE(b.length, tails + 4);
    page.writeUInt32LE(base + links + 16 * b.length, pools[0]);
    page.writeUInt32LE(base + buckets + 16 * a.length, pools[1]);
    page.writeBigInt64LE(BigInt(t.length), record + 76);
  }
  expected.set(page);
  page.set(actual);
  if (find && a.length === 0) {
    assert.throws(() => call(key), error => error === stop);
    api.s.value = frame;
  } else assert.equal(call(key), find ? BigInt.asIntN(64, a[slot(hash(key), a.length)][0]) : undefined);
  assert.equal(api.s.value, frame);
  assert.equal(api.a.value, 0);
  const scratch = frame - base;
  expected.set(page.subarray(scratch, scratch + wasm.scratch_bytes), scratch);
  if (!page.equals(expected)) {
    const at = expected.findIndex((x, i) => x !== page[i]);
    throw Error(`byte ${at} is ${page[at]}, not ${expected[at]}, for ${t.length} types from ${n}`);
  }
}

const type = i => [BigInt(i % 7), BigInt(i * 3), BigInt(-i), BigInt(i % 5), BigInt(i % 3) << 40n];
const some = n => Array.from({length: n}, (_, i) => type(i));
const same = n => Array.from({length: n}, () => type(5));
const linked = (t, size, n = t.length) => chained(size, t.slice(0, n).map(x => [-1n, hash(x)]), n);

// Nothing changes without a new type, whatever the index holds.
run([], [], [], 0);
run(some(3), [], [], 3);
run(some(9), ...linked(some(9), 1024), 9);
run(some(2), [[5n, -9n]], [[7n, 1n]], 2);

// The first index, and new types behind the indexed ones. Equal types
// share a bucket, and so do different ones in a small table.
for (const make of [some, same]) {
  for (const n of [1, 2, 3, 40]) run(make(n), [], [], 0);
  for (const size of [16, 1024]) {
    for (const n of [0, 1, 7, 15]) run(make(16), ...linked(make(16), size, n), n);
  }
}
// An array type has no declaration of its own.
for (const kind of [4n, 5n, 6n]) run([1n, 2n, -1n].map(d => [kind, 3n, 4n, d, 0n]), ...linked([], 4), 0);

// A rebuild ignores the old buckets and links but keeps every hash.
const junk = n => Array.from({length: n}, (_, i) => [BigInt(i * 77), BigInt(-i)]);
const hashes = n => Array.from({length: n}, (_, i) => [BigInt(1000 - i), i % 2 ? -1n - BigInt(i) : BigInt(i) << 50n]);
run(some(8), junk(4), hashes(5), 5);
run(some(8), junk(7), hashes(7), 7);
run(some(200), junk(128), hashes(150), 150);
for (const n of [511, 512, 513, 1024]) run(some(n), junk(1), hashes(n - 3), n - 3);
run(some(1025), ...linked(some(1025), 1024, 1024), 1024);
run(some(1300), ...linked(some(1300), 1024, 1020), 1020);
run(some(1024), ...linked(some(1024), 1024, 1000), 1000);

function trap(t, a, b, n, change) {
  setup(t, a, b, n);
  change?.();
  assert.throws(() => call(type(1)), error => error === stop);
  api.s.value = frame;
  count.traps++;
}
// The contract excludes these inputs. The body stops at its bounds checks.
trap(some(3), ...linked(some(3), 16, 1), 2);
trap(some(3), junk(1), hashes(1), 2);
trap(some(4), ...linked(some(4), 4, 0), -1);
assert(Object.values(count).every(n => n > 0));

const bad = [
  ["pool in the rows", () => page.writeUInt32LE(base + buckets + 8, heads + 8)],
  ["moved cursor", (links, table) => page.writeUInt32LE(base + buckets, table)],
  ["shared pool", links => page.writeUInt32LE(base + links, heads + 8)],
  ["alias tag", () => page.writeUInt32LE(1, tails + 20)],
  ["shared header", () => page.writeUInt32LE(base + heads, record + 72)],
  ["short bucket reservation", (links, table) => {
    page.copy(page, table - 16, table, table + 12);
    page.writeUInt32LE(base + table - 16, heads + 8);
  }],
  ["short link reservation", links => {
    page.copy(page, links - 16, links, links + 12);
    page.writeUInt32LE(base + links - 16, tails + 8);
  }],
];
for (const [label, change] of bad) {
  const t = some(8);
  const [a, b] = linked(t, 4, 3);
  change(...setup(t, a, b, 3));
  assert.throws(() => checkReceiver({signature, wasm}, api.memory, base + record, {
    stack: frame, limit: frame + 4096, lengths: lengths(t, a, b),
  }), RangeError, label);
}
{
  const t = some(8);
  const [a, b] = linked(t, 4, 3);
  setup(t, a, b, 3);
  for (const missing of [undefined, {}, {type_buckets: 1024}, {type_buckets: 2048, type_links: 8}, {type_buckets: 1024, type_links: 9}]) {
    assert.throws(() => checkReceiver({signature, wasm}, api.memory, base + record, {
      stack: frame, limit: frame + 4096, lengths: missing,
    }), RangeError);
  }
}
console.log("Compared", wasm.name, JSON.stringify(count));
