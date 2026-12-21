import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(process.argv[2]);
const index = Number(process.argv[3]);
const start = Number(process.argv[4]);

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
  l.value = sp + 40;
  assert.equal(a.value, 0);

  return (value, prefix, emitted, scratch) => {
    const dst = data + prefix, pool = dst + 20, end = dst + emitted.length;
    mem.fill(0xa5, page);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(emitted, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(end - data, header + 4);
    if (scratch.length) {
      // The second 20-byte local initializes the first one. Both
      // remain visible after the frame pointer has been restored.
      expected.fill(0, sp, sp + 40);
      expected.set(scratch, sp + 20 - scratch.length);
    }
    assert.equal(write(header, value), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    assert.equal(l.value, sp + 40);
    assert.equal(a.value, 0);
    assert.deepEqual(mem.subarray(dst, mem.readUInt32LE(pool)), emitted);
    assert(mem.equals(expected), `cc_u64(${value}) with prefix ${prefix}`);
  };
}

const check = writer(raw);
const values = new Set([0n, 1n, 9n, 42n, 98n, 123n, (1n << 64n) - 1n]);
for (let i = 1n; i <= 19n; ++i) {
  for (const delta of [-1n, 0n, 1n]) values.add(10n ** i + delta);
}
for (const delta of [-1n, 0n, 1n]) values.add((1n << 63n) + delta);
for (const x of values) {
  const digits = Buffer.from(x.toString(10));
  for (const prefix of [0, 17]) check(x, prefix, digits, x < 10n ? [] : digits);
}
console.log("cc_u64 matched", 2 * values.size, "Node cases including scratch contents");

// Require each alternate to be executable and observably different. The
// witness 123 needs at most six scratch bytes even with the changed step.
const witnesses = {
  entry: [10n, ":", ""],
  exit: [9n, "99", "9"],
  start: [123n, "123\0"],
  test: [123n, "23"],
  position: [123n, "1\x002\x003\x00"],
  remainder: [123n, "136"],
  quotient: [123n, "113"],
};
const changes = JSON.parse(process.argv[5]);
assert.deepEqual(Object.keys(changes).sort(), Object.keys(witnesses).sort());
for (const [goal, [offset, value]] of Object.entries(changes)) {
  const bytes = Buffer.from(raw);
  bytes[start + offset] = value;
  const [x, result, scratch = result] = witnesses[goal];
  assert.notEqual(result, x.toString(10));
  writer(bytes)(x, 17, Buffer.from(result), Buffer.from(scratch));
}
console.log("cc_u64 observed distinct, non-trapping outputs for all changed fragments");
