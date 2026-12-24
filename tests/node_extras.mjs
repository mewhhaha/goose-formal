// Run node_extra_index on real memory. Compare every byte of the pages with
// the documented update: the record, all headers, rows and pools.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { checkReceiver } from "../tools/receiver.mjs";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {signature, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
assert.deepEqual(signature.placed, {rows: 8, arrays: [6, 7], scalars: [9]});

let code = expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index, 0, "x");
for (const [i, name] of [[0, "s"], [10, "l"], [11, "a"]]) code = expose(code, i, 3, name);
const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
const stop = new Error("aborted");
imports.goose.abort = () => { throw stop; };
const api = new WebAssembly.Instance(module, imports).exports;
const pages = 16;
const base = api.memory.grow(pages) * 65536;
const page = Buffer.from(api.memory.buffer, base, pages * 65536);
const record = 111;
const headers = {nodes: 1024, node_extra_slots: 1056, node_extra_direct: 1088, node_extras: 1120};
const data = {nodes: 2048, node_extra_slots: 200000, node_extra_direct: 300000, node_extras: 500000};
const stride = {nodes: 64, node_extra_slots: 4, node_extra_direct: 4, node_extras: 32};
const field = {nodes: 16, node_extra_slots: 24, node_extra_direct: 28, node_extras: 32};
const frame = base + 900000 & ~15;
const count = {reused: 0, entered: 0, longer: 0, found: 0, hashed: 0, first: 0, doubled: 0, collisions: 0, traps: 0};

const u64 = x => BigInt.asUintN(64, x);
function home(id, size) {
  const hash = u64(BigInt(id) * 11400714819323198485n);
  return Number((hash ^ hash >> 32n) & BigInt(size - 1));
}

// The slot that holds the key, or the free one behind its chain.
function slot(slots, extras, id) {
  let at = home(id, slots.length);
  while (slots[at] !== 0 && extras[slots[at] - 1][0] !== id) {
    at = (at + 1) % slots.length;
    count.collisions++;
  }
  return at;
}

// The source function, on arrays. A row has seven numbers.
const row = id => [id, -1, -1, -1, -1, -1, -1];
function index({nodes, slots, direct, extras, negative}, id) {
  slots = [...slots];
  direct = [...direct];
  const same = i => [i, {nodes, slots, direct, extras, negative}];
  const added = () => [extras.length, {nodes, slots, direct, extras: [...extras, row(id)], negative}];
  if (id >= 0) {
    if (direct[id]) return count.reused++, same(direct[id] - 1);
    if (id >= direct.length) {
      const size = Math.max(nodes, id + 1, 2 * direct.length, 64);
      while (direct.length < size) direct.push(0);
      count.longer++;
    }
    direct[id] = extras.length + 1;
    count.entered++;
    return added();
  }
  if (slots.length) {
    const entry = slots[slot(slots, extras, id)];
    if (entry) return count.found++, same(entry - 1);
  }
  if (2 * negative >= slots.length) {
    count[slots.length ? "doubled" : "first"]++;
    slots = Array(slots.length ? 2 * slots.length : 32).fill(0);
    extras.forEach(([node], i) => { if (node < 0) slots[slot(slots, extras, node)] = i + 1; });
  }
  slots[slot(slots, extras, id)] = extras.length + 1;
  negative++;
  count.hashed++;
  return added();
}

function write(state) {
  state.slots.forEach((x, i) => page.writeInt32LE(x, data.node_extra_slots + 4 * i));
  state.direct.forEach((x, i) => page.writeInt32LE(x, data.node_extra_direct + 4 * i));
  state.extras.forEach((cells, i) => {
    const at = data.node_extras + 32 * i;
    cells.slice(0, 6).forEach((x, j) => page.writeInt32LE(x, at + 4 * j));
    page.writeBigInt64LE(BigInt(cells[6]), at + 24);
  });
  page.writeBigInt64LE(BigInt(state.negative), record + 36);
}

const lengths = state => ({nodes: state.nodes, node_extra_slots: state.slots.length, node_extra_direct: state.direct.length, node_extras: state.extras.length});
const pool = (name, longest) => data[name] + longest[name] * stride[name];

function setup(state, longest) {
  page.fill(0xa7);
  const rows = lengths(state);
  for (const name in headers) {
    page.writeUInt32LE(base + headers[name], record + field[name]);
    page.writeUInt32LE(base + data[name], headers[name]);
    page.writeUInt32LE(rows[name], headers[name] + 4);
    page.writeUInt32LE(0, headers[name] + 20);
    if (name === "nodes") continue;
    page.writeUInt32LE(base + pool(name, longest), headers[name] + 8);
    page.writeUInt32LE(base + data[name] + rows[name] * stride[name], pool(name, longest));
    page.writeUInt32LE(base + data[name], pool(name, longest) + 8);
  }
  write(state);
  api.s.value = frame;
  api.l.value = frame + wasm.scratch_bytes;
}

const checked = longest => checkReceiver({signature, wasm}, api.memory, base + record, {
  stack: frame, limit: frame + wasm.scratch_bytes, lengths: longest,
  addresses: Object.fromEntries(Object.entries(data).map(([name, at]) => [name, base + at])),
});

// Run one call and return the state behind it.
function run(state, id) {
  const [answer, after] = index(state, id);
  const longest = lengths(after);
  setup(state, longest);
  checked(longest);
  const expected = Buffer.from(page);
  const actual = api.x(base + record, BigInt(id));
  const left = Buffer.from(page);
  page.set(expected);
  write(after);
  for (const name in headers) {
    page.writeUInt32LE(longest[name], headers[name] + 4);
    if (name !== "nodes") page.writeUInt32LE(base + pool(name, longest), pool(name, longest));
  }
  expected.set(page);
  assert.equal(actual, BigInt(answer));
  assert.equal(api.s.value, frame);
  assert.equal(api.a.value, 0);
  expected.set(left.subarray(frame - base, frame - base + wasm.scratch_bytes), frame - base);
  if (!left.equals(expected)) {
    const at = expected.findIndex((x, i) => x !== left[i]);
    throw Error(`byte ${at} is ${left[at]}, not ${expected[at]}, for ${id}`);
  }
  return after;
}

const empty = nodes => ({nodes, slots: [], direct: [], extras: [], negative: 0});

// Ids in the direct index, from the first one to one far behind the end.
// The index grows by chunks of 1024 zeros.
for (const nodes of [0, 5, 64, 100]) {
  let state = empty(nodes);
  for (const id of [3, 3, 0, 63, 64, 3, 127, 128, 1151, 1152, 1153, 0, 5000, 4999]) state = run(state, id);
}
for (const id of [0, 63, 1023, 1024, 1025, 2047, 2048, 2049, 9000]) run(run(empty(1), id), id);

// Negative ids fill the table, collide and make it grow. Each one is asked
// for twice. The rows of other ids lie between them.
let state = empty(3);
for (let i = 1; i <= 80; i++) {
  state = run(state, -i * i);
  state = run(state, -i * i);
  if (i % 3 === 0) state = run(state, i);
}
for (let i = 1; i <= 80; i++) state = run(state, -i * i);
assert.deepEqual([state.slots.length, state.negative], [256, 80]);
// Keys that share a home slot.
state = empty(0);
const keys = [];
for (let id = -1; keys.length < 20; id--) if (home(id, 64) === 63) keys.push(id);
for (const id of [...keys, ...keys]) state = run(state, id);
for (const id of [-(2 ** 31), -1]) state = run(run(state, id), id);

// The condition excludes these inputs, and the body may answer them with
// another record. An entry behind the last row stops at a bounds check.
{
  const bad = {nodes: 2, slots: Array(32).fill(0), direct: [], extras: [row(-7)], negative: 1};
  bad.slots[home(-7, 32)] = 9;
  setup(bad, lengths(bad));
  assert.throws(() => api.x(base + record, -7n), error => error === stop);
  count.traps++;
}
assert(Object.values(count).every(n => n > 0), JSON.stringify(count));

const wrong = [
  ["pool in the rows", l => page.writeUInt32LE(base + data.node_extra_slots + 8, headers.node_extra_slots + 8)],
  ["moved cursor", l => page.writeUInt32LE(base + data.node_extras, pool("node_extras", l))],
  ["shared pool", l => page.writeUInt32LE(base + pool("node_extras", l), headers.node_extra_direct + 8)],
  ["alias tag", () => page.writeUInt32LE(1, headers.node_extras + 20)],
  ["shared header", () => page.writeUInt32LE(base + headers.node_extra_slots, record + field.node_extra_direct)],
];
const full = lengths(index(state, -5)[1]);
for (const [label, change] of wrong) {
  setup(state, full);
  change(full);
  assert.throws(() => checked(full), RangeError, label);
}
for (const missing of [undefined, {}, {...full, node_extras: full.node_extras + 1}]) {
  setup(state, full);
  assert.throws(() => checked(missing), RangeError);
}
console.log("Compared", wasm.name, JSON.stringify(count));
