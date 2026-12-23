// Record call sites with the compiled writer and compare all of memory.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [index, start] = [Number(process.argv[2]), Number(process.argv[3])];
const changes = JSON.parse(process.argv[4]);
const min = -(1n << 63n), max = -min - 1n;

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: record, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, body = page + 259, header = page + 513, data = page + 1025, pool = page + 2049;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  l.value = sp + 48;
  assert.equal(a.value, 0);

  return ([owner, callee, live, node], calls) => {
    const dst = data + 40 * calls;
    mem.fill(0xa5, page);
    mem.writeUInt32LE(header, body + 82);
    mem.writeBigInt64LE(live, body + 42);
    mem.writeBigInt64LE(owner, body + 58);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(calls, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    mem.copy(expected);
    if (callee >= 0n) {
      [owner, callee, live, node, -1n].forEach((x, i) => expected.writeBigInt64LE(x, dst + 8 * i));
      expected.writeUInt32LE(dst + 40, pool);
      expected.writeUInt32LE(calls + 1, header + 4);
    }
    assert.equal(record(body, callee, node), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of the released frame are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 48).equals(expected.subarray(sp + 48)));
  };
}

const cases = [min, -7n, -1n, 0n, 1n, 41n, max].map((x, i, all) =>
  [all[(i + 2) % 7], x, all[(i + 3) % 7], all[(i + 5) % 7]]);
const run = writer(raw);
for (const item of cases) for (const calls of [0, 3]) run(item, calls);
console.log("cc_region_call matched", 2 * cases.length, "calls");

for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(cases.some((item) => { try { other(item, 3); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
