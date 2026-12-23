// Compare the private function with the traced memo writes in full memory.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {expose} from "./expose.mjs";

const {index, digest, types, nodes, cases, edits} = JSON.parse(readFileSync(0));
const original = readFileSync(process.argv[2]);
assert.equal(createHash("sha256").update(original).digest("hex"), digest);

function exercise(raw, tests) {
  const module = new WebAssembly.Module(expose(expose(expose(raw, index), 11, 3, "a"), 1, 3, "s"));
  const imports = {};
  for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
    (imports[mod] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value, bytes = 180 * types.length + 64 * nodes.length + 4096;
  assert.equal(a.value, 0);
  const p = memory.grow(Math.ceil(bytes / 65536)) * 65536 + 31;
  const mem = Buffer.from(memory.buffer);
  mem.fill(0x5b, p);
  const nodeRows = p + 1001, typeRows = nodeRows + 64 * nodes.length + 53;
  function header(offset, at, data, count) {
    mem.writeUInt32LE(at, p + offset);
    mem.writeUInt32LE(data, at);
    mem.writeUInt32LE(count, at + 4);
    mem.writeUInt32LE(0, at + 20);
  }
  header(16, p + 733, nodeRows, nodes.length);
  header(20, p + 830, typeRows, types.length);
  const wide = (v, at) => mem.writeBigInt64LE(BigInt(v), at);
  nodes.forEach((n, i) => {
    const at = nodeRows + 64 * i;
    wide(n.flags, at + 8);
    mem.writeInt32LE(n.first, at + 24);
    mem.writeInt32LE(n.next, at + 32);
    mem.writeInt32LE(n.type, at + 48);
  });
  types.forEach((t, i) => {
    const at = typeRows + 180 * i;
    for (const [key, offset] of Object.entries({kind: 0, element: 8, count: 16, declaration: 24,
                                               first: 32, mode: 72, width: 88, pool: 104})) {
      wide(t[key], at + offset);
    }
    mem.writeInt32LE(-1, at + 160);
    mem.writeUInt32LE(0xffffffff, at + 164);
  });
  const baseline = Buffer.from(mem), expected = Buffer.from(mem);
  const update = rows => rows.forEach(([i, tag, flags]) => {
    expected.writeInt32LE(tag, typeRows + 180 * i + 160);
    expected.writeUInt32LE(flags >>> 0, typeRows + 180 * i + 164);
  });
  let count = 0;
  for (const [name, {initial, steps}] of Object.entries(tests)) {
    baseline.copy(expected);
    update(initial);
    expected.copy(mem);
    for (const [key, own, result, writes] of steps) {
      update(writes);
      assert.equal(x(p, BigInt(key), own), result, "wrong result " + name);
      assert.equal(a.value, 0);
      assert.equal(s.value, stack);
      assert.equal(memory.buffer, mem.buffer);
      assert(mem.equals(expected), "wrong write " + name);
      ++count;
    }
  }
  return count;
}

const count = exercise(original, cases);
for (const [label, at, old, next, name] of edits) {
  const changed = Buffer.from(original), after = Buffer.from(next, "hex");
  assert.equal(changed.subarray(at, at + after.length).toString("hex"), old);
  after.copy(changed, at);
  assert(WebAssembly.validate(changed), label);
  // A trap or malformed module must never count as a changed answer.
  assert.throws(() => exercise(changed, {[name]: cases[name]}),
    {name: "AssertionError", message: new RegExp("^wrong (result|write) " + name)}, label);
}
console.log("cc_relative_fields", index, count, "Wasm calls, full memory,", edits.length, "rejected edits");
