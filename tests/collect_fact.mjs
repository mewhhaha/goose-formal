// Compare the optimized function with an independent model of its page.
// Export the original function for this instance. No instruction is replaced.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { checkStores } from "../tools/receiver.mjs";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {wasm, signature} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const [facts, entries, slots, used, overflow] = signature.projected.observed;
assert.deepEqual([facts, entries, slots].map(t => t.table.stride), [16, 16, 4]);
const module = new WebAssembly.Module(
  expose(expose(expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index), 0, 3, "s"), 10, 3, "l"));
const imports = {};
for (const {module: ns, name} of WebAssembly.Module.imports(module)) {
  (imports[ns] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, start, 65536);
const record = 64, area = new Map([[facts, 1024], [entries, 8192], [slots, 16384]]);

// Each table is an array of rows. A fact also has a literal that the
// function never touches.
function seed(state) {
  page.fill(0x5b);
  for (const [table, rows] of [[facts, state.facts], [entries, state.entries], [slots, state.slots]]) {
    page.writeUInt32LE(start + area.get(table), record + table.offset);
    page.writeUInt32LE(rows.length, record + table.offset + 4);
  }
  state.facts.forEach(([flags, calls], i) => {
    page.writeUInt32LE(flags, area.get(facts) + 16 * i);
    page.writeInt32LE(calls, area.get(facts) + 16 * i + 4);
  });
  state.entries.forEach(([symbol, flags, calls], i) => {
    page.writeBigInt64LE(symbol, area.get(entries) + 16 * i);
    page.writeUInt32LE(flags, area.get(entries) + 16 * i + 8);
    page.writeInt32LE(calls, area.get(entries) + 16 * i + 12);
  });
  state.slots.forEach((entry, i) => page.writeInt32LE(entry, area.get(slots) + 4 * i));
  page.writeBigInt64LE(state.used, record + used.offset);
  page.writeUInt8(state.overflow, record + overflow.offset);
}

const addresses = [Object.fromEntries([...area].map(([table, at]) => [table.name, start + at]))];
const spot = [start + record];
const frame = {stack: api.s.value, limit: api.l.value};
const layout = () => checkStores({signature, wasm}, api.memory, spot, {...frame, addresses});

const totals = {direct: 0, joined: 0, inserted: 0, full: 0, collided: 0, wrapped: 0};
// The order in which slots are tried, written as a plain list.
function order(symbol, size) {
  const mask = BigInt(size) - 1n;
  const list = [Number(BigInt.asUintN(64, symbol ^ (symbol >> 11n)) & mask)];
  while (list.length <= size) list.push(Number(BigInt(list.at(-1) + 1) & mask));
  return list;
}

function after(state, symbol, flags, calls) {
  const next = structuredClone(state);
  if (!state.slots.length) {
    const row = next.facts[Number(symbol)];
    row[0] = (row[0] | flags) >>> 0;
    row[1] += calls;
    totals.direct++;
    return next;
  }
  const way = order(symbol, state.slots.length);
  const step = way.findIndex(i => state.slots[i] < 0 || state.entries[state.slots[i]][0] === symbol);
  assert(step >= 0, "the probe would not end");
  if (step) totals.collided++;
  if (way[step] < way[0]) totals.wrapped++;
  const found = state.slots[way[step]];
  if (found >= 0) {
    const row = next.entries[found];
    row[1] = (row[1] | flags) >>> 0;
    row[2] += calls;
    totals.joined++;
  } else if (Number(state.used) === state.entries.length) {
    next.overflow = 1;
    totals.full++;
  } else {
    next.entries[Number(state.used)] = [symbol, flags, calls];
    next.slots[way[step]] = Number(state.used);
    next.used++;
    totals.inserted++;
  }
  return next;
}

function run(state, symbol, flags, calls) {
  const next = after(state, symbol, flags, calls);
  seed(next);
  const wanted = Buffer.from(page);
  seed(state);
  layout();
  assert.equal(api.x(start + record, symbol, flags | 0, calls), undefined);
  assert(page.equals(wanted), `unexpected effect for ${symbol} on ${state.slots}`);
  return next;
}

let random = 7;
const pick = n => (random = Math.imul(random, 1103515245) + 12345 >>> 0, (random >>> 8) % n);
const word = () => (pick(65536) * 65536 + pick(65536)) >>> 0;
const blank = (size, room) => ({
  facts: Array.from({length: 6}, () => [word(), pick(1000) - 500]),
  entries: Array.from({length: room}, () => [BigInt(pick(9)) - 4n, word(), pick(1000)]),
  slots: Array(size).fill(-1), used: 0n, overflow: 0,
});

for (let i = 0; i < 400; i++) {
  run({...blank(0, i % 3), used: BigInt(i) - 200n, overflow: i & 1}, BigInt(i % 6), word(), pick(2000) - 1000);
}
// Fill empty storage symbol by symbol. The symbols collide often: small
// ones, some that differ only above bit 11, negative ones and the limits.
const max = (1n << 63n) - 1n;
const symbols = [0n, 1n, 2n, 3n, 4n, 8n, 16n, 2048n, 4096n, 2049n, -1n, -2n, -2048n, max, -max - 1n, 1n << 40n];
for (let round = 0; round < 800; round++) {
  // Other lengths also work, but the mask then reaches only some slots.
  const size = [1, 2, 4, 8, 16, 3, 6, 12][round % 8];
  let state = blank(size, 1 + pick(size));
  if (round & 1) state.slots = state.slots.map(() => -1 - pick(1 << 30));
  for (let i = 0; i < 24; i++) {
    const symbol = symbols[pick(symbols.length)];
    // Without a free slot only a known symbol ends the probe.
    if (!order(symbol, size).some(i => state.slots[i] < 0 || state.entries[state.slots[i]][0] === symbol)) continue;
    state = run(state, symbol, (word() & word()) >>> 0, pick(200) - 100);
  }
}
// The compiled sum wraps like the source with checks removed.
const wrapping = blank(0, 0);
wrapping.facts[2][1] = 2147483647;
seed(wrapping);
api.x(start + record, 2n, 0, 1);
assert.equal(page.readInt32LE(area.get(facts) + 36), -2147483648);
// A symbol outside the facts and an entry number outside the entries stop the program.
for (const [state, symbol] of [[blank(0, 1), 6n], [blank(0, 1), -1n], [{...blank(2, 1), slots: [1, 1]}, 0n],
  [{...blank(2, 2), used: 3n}, 0n], [{...blank(2, 2), used: -1n}, 0n]]) {
  seed(state);
  assert.throws(() => api.x(start + record, symbol, 1, 1));
}
// The model needs the record and its slices apart. The caller checks that.
seed({...blank(2, 2)});
page.writeUInt32LE(start + area.get(entries) + 16, record + slots.offset);
assert.throws(() => checkStores({signature, wasm}, api.memory, spot, frame), /payload overlaps/);
page.writeUInt32LE(start + record + 8, record + slots.offset);
assert.throws(() => checkStores({signature, wasm}, api.memory, spot, frame), /overlaps/);
assert.throws(() => checkStores({signature: {...signature, stores: [1]}, wasm}, api.memory, spot, frame), /written records/);
assert(Object.values(totals).every(n => n > 40), JSON.stringify(totals));
console.log("opt_collect_fact matched the whole page", JSON.stringify(totals));
