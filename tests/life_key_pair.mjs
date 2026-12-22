// The harness supplies the verified instruction bytes of life_set_live.
// Only the quoted load and store execute in Wasm. JS supplies their operands.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

function operations(code) {
  assert.equal(code.length, 6860);
  const load = code.subarray(6495, 6498), store = code.subarray(6515, 6518);
  assert.equal(load.toString("hex"), "290300");
  assert.equal(store.toString("hex"), "370300");
  assert.deepEqual(store, code.subarray(6314, 6317));
  const vec = a => [a.length, ...a];
  const section = (id, a) => [id, ...vec(a)];
  const body = (...ops) => vec([0, ...ops, 11]);
  const mod = new WebAssembly.Module(Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [2, 96, 1, 127, 1, 126, 96, 2, 127, 126, 0]),
    ...section(3, [2, 0, 1]), ...section(5, [1, 1, 1, 1]),
    ...section(7, [3, 1, 109, 2, 0, 1, 114, 0, 0, 1, 119, 0, 1]),
    ...section(10, [2, ...body(32, 0, ...load), ...body(32, 0, 32, 1, ...store)]),
  ]));
  return new WebAssembly.Instance(mod).exports;
}

const {m, r: read, w: write} = operations(readFileSync(0));
const mem = Buffer.from(m.buffer), owner = 128;
const layout = [[60, 1320, 64, 21], [88, 1832, 88, 8], [89, 1856, 96, 8]];

function initialize(flag) {
  mem.fill(0);
  mem.fill(0xa5, 104);
  mem.fill(0, owner, owner + 5048);
  for (const [, offset, base] of layout) {
    mem.writeUInt32LE(base, owner + offset);
    mem.writeUInt32LE(1, owner + offset + 4);
  }
  mem[84] = flag;
  mem.writeBigUInt64LE(1n, 88);
  mem.writeBigUInt64LE(1n, 96);
}

function bind() {
  const ranges = [[owner, owner + 5048]], fields = new Map();
  for (const [id, offset, expected, stride] of layout) {
    const header = owner + offset;
    const base = mem.readUInt32LE(header), count = mem.readUInt32LE(header + 4);
    assert.equal(mem.readUInt32LE(header + 20), 0, "inline");
    // Check the full end before any narrowing to Wasm32.
    const end = BigInt(base) + BigInt(stride) * BigInt(count);
    assert.ok(end <= 2n ** 32n, "wrap");
    assert.ok(end <= BigInt(mem.length), "memory");
    assert.equal(count, 1, "length");
    assert.equal(base % 8, 0, "alignment");
    assert.ok(ranges.every(([lo, hi]) => hi <= base || Number(end) <= lo), "alias");
    ranges.push([base, Number(end)]);
    fields.set(id, {base, count, offset, expected});
  }
  for (const {base, expected} of fields.values()) assert.equal(base, expected, "base");
  assert.ok(mem[84] < 2, "flag");
  return fields;
}

function select(fields, id, offset, i) {
  const field = fields.get(id);
  assert.ok((id === 88 || id === 89) && field?.offset === offset, "field");
  assert.ok(Number.isInteger(i) && i >= 0 && i < field.count, "row");
  return field.base + i * 8;
}

for (const flag of [0, 1]) {
  initialize(flag);
  const fields = bind(), expected = Buffer.from(mem);
  const key = fields.get(60).base + 20;
  const data = select(fields, 88, 1832, 0), summary = select(fields, 89, 1856, 0);
  write(data, read(data) & ~1n);
  expected.fill(0, 88, 96);
  assert.deepEqual(mem, expected);
  assert.equal(read(data), 0n);
  assert.equal(read(summary), 1n);
  write(summary, read(summary) & ~1n);
  expected.fill(0, 96, 104);
  assert.deepEqual(mem, expected);
  assert.equal(read(summary), 0n);
  assert.equal(mem[key], flag);
}

// A separate high-byte control distinguishes a short write.
mem.fill(0xff, 96, 104);
const wide = Buffer.from(mem);
write(96, 0n);
wide.fill(0, 96, 104);
assert.deepEqual(mem, wide);

function reject(message, change) {
  initialize(1);
  change();
  assert.throws(bind, e => e.message.startsWith(message));
}
const dataHeader = owner + 1832, summaryHeader = owner + 1856;
reject("alias", () => mem.writeUInt32LE(88, summaryHeader));
reject("alias", () => mem.writeUInt32LE(80, dataHeader));
reject("alias", () => mem.writeUInt32LE(owner, summaryHeader));
reject("alignment", () => mem.writeUInt32LE(97, summaryHeader));
reject("base", () => {
  mem.writeUInt32LE(96, dataHeader);
  mem.writeUInt32LE(88, summaryHeader);
});
reject("wrap", () => mem.writeUInt32LE(0xfffffffc, summaryHeader));
reject("wrap", () => mem.writeUInt32LE(0x20000000, summaryHeader + 4));
reject("length", () => mem.writeUInt32LE(0, summaryHeader + 4));
reject("memory", () => mem.writeUInt32LE(65536, summaryHeader));
reject("inline", () => mem.writeUInt32LE(1, summaryHeader + 20));
reject("flag", () => mem.writeUInt8(2, 84));
initialize(1);
const fields = bind();
assert.throws(() => select(fields, 89, 1832, 0), /field/);
for (const i of [1, -1, 0x20000000]) assert.throws(() => select(fields, 88, 1832, i), /row/);
console.log("Flat Wasm load/store, two flags, full memory, width and 15 fixture rejections");
