// Run the optimized cache writer with its actual append and forwarding helpers.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const index = Number(process.argv[2]);
const mod = new WebAssembly.Module(
  expose(expose(expose(expose(raw, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
const imports = {};
for (const {module, name} of WebAssembly.Module.imports(mod)) {
  (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const { x: write, memory, s: sp, l: limit, a: aliases } = new WebAssembly.Instance(mod, imports).exports;
const page = memory.grow(1) * 65536;
const frame = page + 64, header = page + 259, view = page + 513, data = page + 1029;
const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
sp.value = frame;
limit.value = frame + 48;
assert.equal(aliases.value, 0);

function check(value, tag, prefix) {
  const digits = Buffer.from(value.toString(10), "ascii");
  const text = Buffer.concat([tag, Buffer.of(61), digits, Buffer.of(10)]);
  const dst = data + prefix, end = dst + text.length, pool = dst + tag.length + 66;
  mem.fill(0xa5, page);
  mem.fill(0, header, header + 24);
  mem.writeUInt32LE(data, header);
  mem.writeUInt32LE(prefix, header + 4);
  mem.writeUInt32LE(pool, header + 8);
  mem.writeUInt32LE(dst, pool);
  mem.writeUInt32LE(data, pool + 8);
  tag.copy(mem, view);
  for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
  mem.copy(expected);
  expected.set(text, dst);
  expected.set(digits, frame + 32 - digits.length);
  expected.writeUInt32LE(end, pool);
  expected.writeUInt32LE(end - data, header + 4);
  const input = BigInt(tag.length) << 32n | BigInt(view);
  assert.equal(write(header, input, value), undefined);
  assert.equal(memory.buffer, mem.buffer);
  assert.equal(sp.value, frame);
  assert.equal(limit.value, frame + 48);
  assert.equal(aliases.value, 0);
  assert.deepEqual(mem.subarray(dst, end), text);
  assert.deepEqual(mem.subarray(frame, frame + 48), expected.subarray(frame, frame + 48));
  assert(mem.equals(expected), "unexpected memory change");
}

const min = -(1n << 63n), max = -min - 1n;
const values = new Set([min, min + 1n, -1n, 0n, 1n, max - 1n, max]);
for (let power = 1n; power <= max; power *= 10n) {
  for (const delta of [-1n, 0n, 1n]) {
    values.add(power + delta);
    values.add(-power - delta);
  }
}
const tags = [Buffer.alloc(0), Buffer.from("target"), Buffer.of(0xff, 0, 61, 10, 0x80)];
for (const value of values) {
  for (const tag of tags) {
    for (const prefix of [0, 17]) check(value, tag, prefix);
  }
}
console.log("cache_append_int_field matched", 2 * tags.length * values.size, "appends including scratch bytes");
