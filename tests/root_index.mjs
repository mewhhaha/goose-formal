// Execute one copy of the complete optimized writer and its existing reader.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {expose} from "./expose.mjs";

const raw = readFileSync(0);
assert(WebAssembly.validate(raw));
const exported = expose(expose(expose(raw, 489, 0, "r"), 490, 0, "w"), 11, 3, "a");
const module = new WebAssembly.Module(exported), imports = {};
for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
  (imports[mod] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
}
const {memory, r, w, a} = new WebAssembly.Instance(module, imports).exports;
const page = memory.grow(1) * 65536;
const mem = Buffer.from(memory.buffer), c = page + 64;
mem.fill(0xa5, page);
mem.fill(0, c, c + 2568);

// Give each table a separate contiguous reservation followed by its pool.
// The node tail is deliberately nonzero even in the spare sixth slot.
function table(offset, data, values, stride, capacity) {
  const h = c + offset, pool = data + capacity * stride;
  mem.writeUInt32LE(data, h);
  mem.writeUInt32LE(values.length, h + 4);
  mem.writeUInt32LE(pool, h + 8);
  mem.fill(0, pool, pool + 16);
  mem.writeUInt32LE(data + values.length * stride, pool);
  mem.writeUInt32LE(data, pool + 8);
  values.flat().forEach((x, i) => mem.writeInt32LE(x, data + 4 * i));
  return {h, data, pool};
}

// Each published CheckRoot holds (value, root, kind, next). Pass the row
// index 3 to the writer, distinct from both its key 4 and root field 10.
const roots = [[0, 7, 0, -1], [1, 8, 0, -1], [-1, 9, 0, -1], [4, 10, 0, -1]];
const row = roots.length - 1, key = roots[row][0];
table(140, page + 4096, roots, 16, 4);
const {h, data, pool} = table(164, page + 4608, [0, 1], 4, 6);
const sym = table(188, page + 5120, [2], 4, 1);
const keys = [0, 1, 2, 3, 4, 5, -1, -2];

function lookup() {
  const saved = Buffer.from(mem);
  const heads = keys.map(i => Number(r(c, BigInt(i))));
  assert.equal(memory.buffer, mem.buffer);
  assert(mem.equals(saved));
  assert.equal(a.value, 0);
  return heads;
}

const before = Buffer.from(mem);
assert.equal(a.value, 0);
assert.deepEqual(lookup(), [0, 1, -1, -1, -1, -1, 2, -1]);
assert.equal(w(c, BigInt(key), BigInt(row)), undefined);
assert.equal(memory.buffer, mem.buffer);
assert.equal(a.value, 0);
const length = mem.readUInt32LE(h + 4), cursor = mem.readUInt32LE(pool) - data;
assert(length >= 2 && length <= 6);
assert.equal(cursor, length * 4);

// Except for length, pool cursor and new slots, compare every byte. This
// includes both other arrays, all pointers, the old prefix and spare space.
before.writeUInt32LE(length, h + 4);
before.writeUInt32LE(data + cursor, pool);
mem.copy(before, data + 8, data + 8, data + cursor);
assert(mem.equals(before));
const nodes = Array.from({length}, (_, i) => mem.readInt32LE(data + 4 * i));
const symbols = [mem.readInt32LE(sym.data)];
console.log(JSON.stringify({keys, nodes, symbols, heads: lookup()}));
