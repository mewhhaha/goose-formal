// Run a compiled writer that counts up CcBody.serial and returns the old number.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [name, index, start] = [process.argv[2], Number(process.argv[3]), Number(process.argv[4])];
const changes = JSON.parse(process.argv[5]);
const last = { cc_ref_temp: "=0;\n", cc_ref_start: "=" }[name];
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
  const sp = page + 64, record = page + 259, header = page + 513, data = page + 1025;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  // The called number writer takes its frame from the same stack.
  l.value = sp + 128;
  assert.equal(a.value, 0);

  return (serial, prefix) => {
    const output = Buffer.from(`GRef g_v${serial}${last}`, "ascii");
    const dst = data + prefix, pool = data + 2048;
    mem.fill(0xa5, page);
    mem.writeUInt32LE(header, record);
    mem.writeBigInt64LE(serial, record + 25);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(output, dst);
    expected.writeUInt32LE(dst + output.length, pool);
    expected.writeUInt32LE(prefix + output.length, header + 4);
    expected.writeBigInt64LE(serial + 1n, record + 25);
    assert.equal(write(record), serial);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of released frames are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 128).equals(expected.subarray(sp + 128)));
  };
}

const serials = [-max - 1n, -101n, -1n, 0n, 1n, 9n, 10n, 99n, 100n, 12345n, max - 1n];
const run = writer(raw);
for (const serial of serials) for (const prefix of [0, 17]) run(serial, prefix);
console.log(name, "returned", 2 * serials.length, "numbers and kept their successors");

// Each listed change runs and gives another result for some number.
for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(serials.some((serial) => { try { other(serial, 17); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
