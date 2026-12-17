// Invoke the private recursive routines without changing the code section.
// All pointer and table storage is disjoint from the initial memory.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { checkByteGraph } from "./byte_graph.mjs";
import { expose } from "./expose.mjs";

const [modulePath, root] = process.argv.slice(2);
const {byte, sizeIndex, frameIndex, expected, order, children} = JSON.parse(readFileSync(join(root, "plan.json")));
const original = readFileSync(modulePath);
const binary = expose(expose(expose(original, sizeIndex, 0, "x"), frameIndex, 0, "y"), 11, 3, "a");
const module = new WebAssembly.Module(expose(binary, byte.index, 0, "z"));
const imports = {};
for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
  (imports[mod] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const {exports: {x: sizeClass, y: frameSize, z: byteRecord, a: stack, memory}} = new WebAssembly.Instance(module, imports);
const types = readFileSync(join(root, "types.bin"));
const nodes = readFileSync(join(root, "nodes.bin"));
assert.equal(types.length, 180 * expected.length);
const p = 31 + memory.grow(Math.ceil((nodes.length + types.length + 4096) / 65536)) * 65536;
const mem = Buffer.from(memory.buffer);
const start = p + 1001;
const sp = stack.value;
mem.fill(0x5b, p);
function table(offset, header, address, data, stride) {
  mem.writeUInt32LE(header, p + offset);
  mem.writeUInt32LE(address, header);
  mem.writeUInt32LE(data.length / stride, header + 4);
  mem.writeUInt32LE(0, header + 20);
  data.copy(mem, address);
}
table(16, p + 733, start + types.length + 53, nodes, 64);
table(20, p + 830, start, types, 180);
const baseline = Buffer.from(mem);
const tag = i => start + i * 180 + 160;
const unchanged = bytes => {
  assert.equal(stack.value, sp);
  assert.equal(memory.buffer, mem.buffer);
  if (!mem.equals(bytes)) {
    const n = mem.findIndex((v, i) => v !== bytes[i]);
    assert.fail("unexpected write at byte " + (n - start));
  }
};
const cache = i => [mem.readInt32LE(tag(i)), mem.readUInt32LE(tag(i)+4),
                     String(mem.readBigInt64LE(tag(i)+8)), mem.readInt32LE(tag(i)+16)];

const byteCache = checkByteGraph(byteRecord, p, mem, start, baseline, unchanged, byte);
assert.equal(sizeClass(p, -1n), 0n);
assert.equal(frameSize(p, -1n), 0n);
assert.equal(frameSize(p, BigInt(order.length)), 0n);
unchanged(baseline);

function run(fn, column, indices) {
  for (const i of indices) {
    assert.equal(fn(p, BigInt(i)), BigInt(expected[i][column]), "wrong " + ["class", "frame"][column] + " at " + i);
    assert.equal(stack.value, sp);
  }
}

// Visiting parents first exercises both recursive evaluation and shared hits.
const reversed = [...order].reverse();
run(sizeClass, 0, order);
const wanted = Buffer.from(baseline);
for (const i of order) {
  wanted.writeInt32LE(i, tag(i));
  wanted.writeUInt32LE(expected[i][0] + 1, tag(i)+4);
}
unchanged(wanted);
run(sizeClass, 0, reversed);
unchanged(wanted);

// On the additional small graphs also isolate each call. Check every
// byte outside the reachable rows' memo fields before issuing another.
if (children) {
  for (const id of order) {
    const closure = new Set([id]);
    for (const i of closure) for (const j of children[i]) closure.add(j);
    for (const [fn, col] of [[sizeClass, 0], [frameSize, 1]]) {
      baseline.copy(mem);
      run(fn, col, [id]);
      for (const i of closure) baseline.copy(mem, tag(i), tag(i), tag(i) + (col ? 20 : 8));
      unchanged(baseline);
    }
  }
  wanted.copy(mem);
}

const results = [];
for (const cold of [false, true]) {
  if (cold) {
    baseline.copy(mem);
    baseline.copy(wanted);
  } else {
    // Preserve an unrelated bit through all transitive setters.
    for (const i of order) {
      const flags = (1 << 29) | (expected[i][0] + 1);
      mem.writeUInt32LE(flags, tag(i)+4);
      wanted.writeUInt32LE(flags, tag(i)+4);
    }
  }
  run(frameSize, 1, order);
  results.push(expected.map((_, i) => cache(i)));
  for (const i of order) {
    const [id, flags, frame] = cache(i);
    assert.equal(id, i);
    assert(flags & (1 << 21));
    assert.equal(frame, expected[i][1]);
    // Slots 0, 2, 4, 10, 12, 24 and region/frame validity are
    // checked in Python. Other bits must survive a hit or be cleared.
    const writes = 0x03303c3f;
    const keep = cold ? 0 : (1 << 29);
    assert.equal(flags & ~writes, keep);
    if (!cold) assert.equal(flags & 3, expected[i][0] + 1);
    wanted.writeInt32LE(i, tag(i));
    wanted.writeUInt32LE(flags, tag(i)+4);
    wanted.writeBigInt64LE(BigInt(frame), tag(i)+8);
    if (flags & (1 << 20)) wanted.writeInt32LE(mem.readInt32LE(tag(i)+16), tag(i)+16);
  }
  unchanged(wanted);
  run(frameSize, 1, reversed);
  unchanged(wanted);
}

// A matching tag cannot establish cache freshness. Demonstrate why the
// witness checker also compares each live value with its fresh equation.
mem.writeBigInt64LE(-7n, tag(0)+8);
assert.equal(frameSize(p, 0n), -7n);
const stale = cache(0);
const wrong = (expected[0][0] + 1) % 3;
mem.writeUInt32LE(wrong + 1, tag(0)+4);
assert.equal(sizeClass(p, 0n), BigInt(wrong));
process.stdout.write(JSON.stringify({results, byteCache, stale, staleClass: cache(0)}));
