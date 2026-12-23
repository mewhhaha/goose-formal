// Observe cc_number's output in a flat byte buffer with room for the longest i64.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const index = Number(process.argv[2]);
const start = Number(process.argv[3]);
const min = -(1n << 63n), max = -min - 1n;

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, header = page + 257, data = page + 513;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  l.value = sp + 72;
  assert.equal(a.value, 0);

  return (value, prefix, text) => {
    assert(value >= min && value <= max);
    const bytes = Buffer.from(text, "ascii");
    assert(bytes.length <= 20);
    const dst = data + prefix, pool = dst + 20, end = dst + bytes.length;
    mem.fill(0xa5, page);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(bytes, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(end - data, header + 4);
    assert.equal(write(header, value), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    assert.equal(l.value, sp + 72);
    assert.equal(a.value, 0);
    assert.equal(mem.readUInt32LE(header + 4), end - data);
    assert.equal(mem.readUInt32LE(pool), end);
    assert.deepEqual(mem.subarray(dst, end), bytes);
    // The contents of the released frame are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 72).equals(expected.subarray(sp + 72)));
  };
}

const values = new Set([min, min + 1n, -1n, 0n, 1n, max - 1n, max]);
for (let power = 1n; power <= max; power *= 10n) {
  for (const delta of [-1n, 0n, 1n]) {
    values.add(power + delta);
    values.add(-power - delta);
  }
}
assert.equal(values.size, 117);
const check = writer(raw);
for (const value of values) {
  for (const prefix of [0, 17]) check(value, prefix, value.toString(10));
}
console.log("cc_number matched", 2 * values.size, "signed decimal appends");

// Require executable, distinguishable output from each changed constant.
for (const [offset, opcode, old, changed, input, output] of [
  [108, 0x42, 48, 49, 0n, "1"],
  [1376, 0x41, 45, 43, min, "+9223372036854775808"],
]) {
  const alternate = Buffer.from(raw);
  assert.equal(alternate[start + offset], opcode);
  assert.equal(alternate[start + offset + 1], old);
  alternate[start + offset + 1] = changed;
  assert.notEqual(output, input.toString(10));
  writer(alternate)(input, 17, output);
}
console.log("Observed changed zero digit and signed-minimum sign");
