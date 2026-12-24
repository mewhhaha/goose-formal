// Run a compiled writer that searches a table before it counts up CcBody.serial.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [name, index, start] = [process.argv[2], Number(process.argv[3]), Number(process.argv[4])];
const changes = JSON.parse(process.argv[5]);
const max = (1n << 63n) - 1n;

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, record = page + 259, header = page + 513, table = page + 541, rows = page + 600;
  const data = page + 1025, pool = page + 4096;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  // The called writers take their frames from the same stack.
  l.value = sp + 128;
  assert.equal(a.value, 0);

  // Each row holds a value, the address of its channel and a capability.
  return ({serial, value, channels}, prefix) => {
    const found = value < 0n ? undefined : channels.find(([key]) => key === value)?.[1];
    const stops = found !== undefined && found >= 0n;
    const output = Buffer.from(stops ? "" : `GRef g_v${serial}=g_ref(&g_v${value});\n`, "ascii");
    const dst = data + prefix;
    mem.fill(0xa5, page);
    mem.writeUInt32LE(header, record);
    mem.writeBigInt64LE(serial, record + 25);
    mem.writeUInt32LE(table, record + 106);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    mem.fill(0, table, table + 24);
    mem.writeUInt32LE(rows, table);
    mem.writeUInt32LE(channels.length, table + 4);
    channels.forEach(([key, address], i) => {
      mem.writeBigInt64LE(key, rows + 24 * i);
      mem.writeBigInt64LE(address, rows + 24 * i + 8);
      mem.writeBigInt64LE(77n, rows + 24 * i + 16);
    });
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(output, dst);
    expected.writeUInt32LE(dst + output.length, pool);
    expected.writeUInt32LE(prefix + output.length, header + 4);
    if (!stops) expected.writeBigInt64LE(serial + 1n, record + 25);
    assert.equal(write(record, value), stops ? found : serial);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of released frames are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 128).equals(expected.subarray(sp + 128)));
  };
}

const cases = [];
for (const serial of [-max - 1n, -1n, 0n, 9n, 100n, max - 1n]) {
  for (const channels of [[], [[4n, 7n]], [[5n, 8n], [4n, -1n], [4n, 7n]], [[5n, 8n], [4n, 0n], [4n, 7n]], [[-1n, 3n], [max, 9n]]]) {
    for (const value of [4n, 5n, -1n, 0n, max]) cases.push({serial, value, channels});
  }
}
const run = writer(raw);
for (const item of cases) for (const prefix of [0, 17]) run(item, prefix);
console.log(name, "ran", 2 * cases.length, "searches and counted only after a miss");

// Each listed change runs and gives another result for some input.
for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(cases.some((item) => { try { other(item, 17); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
