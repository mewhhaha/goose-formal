// Run the complete linked caller. Only add exports for the entry, aliases
// and stack pointer. Every instruction edit below gets its own fresh copy.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {join} from "node:path";
import {expose} from "./expose.mjs";

const [path, dir] = process.argv.slice(2);
const {digest, caller, scan, cases, edits} = JSON.parse(readFileSync(0));
const original = readFileSync(path);
assert.equal(createHash("sha256").update(original).digest("hex"), digest);
const types = readFileSync(join(dir, "types.bin"));
const nodes = readFileSync(join(dir, "nodes.bin"));

function exercise(raw, tests) {
  assert(WebAssembly.validate(raw));
  const bytes = expose(expose(expose(raw, caller.function_index), 11, 3, "a"), 1, 3, "s");
  const module = new WebAssembly.Module(bytes), imports = {};
  for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
    (imports[mod] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value;
  const p = memory.grow(Math.ceil((types.length + nodes.length + 2048) / 65536)) * 65536 + 31;
  const mem = Buffer.from(memory.buffer), start = p + 1001;
  mem.fill(0x5b, p);
  function table(offset, header, data, rows, stride) {
    mem.writeUInt32LE(header, p + offset);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(rows.length / stride, header + 4);
    mem.writeUInt32LE(0, header + 20);
    rows.copy(mem, data);
  }
  table(16, p + 733, start + types.length + 53, nodes, 64);
  table(20, p + 830, start, types, 180);
  const baseline = Buffer.from(mem), expected = Buffer.from(mem);
  function update(changes) {
    for (const [i, tag, flags, frame, width] of changes) {
      const at = start + 180 * i;
      expected.writeInt32LE(tag, at + 160);
      expected.writeUInt32LE(flags, at + 164);
      expected.writeBigInt64LE(BigInt(frame), at + 168);
      expected.writeInt32LE(width, at + 176);
    }
  }
  for (const [name, {key, initial, result, writes}] of Object.entries(tests)) {
    baseline.copy(expected);
    update(initial);
    expected.copy(mem);
    update(writes);
    for (let pass = 0; pass < 2; pass++) {
      assert.equal(x(p, BigInt(key)), result, name);
      assert.equal(a.value, 0);
      assert.equal(s.value, stack);
      assert.equal(memory.buffer, mem.buffer);
      assert(mem.equals(expected), "wrong memory after " + name);
    }
  }
}

exercise(original, cases);

// Each variant must validate and run to the precise alternate result and
// memory state. An unrelated write, a trap or an unchanged result fails.
function reject(body, name, before, after, {result, writes}) {
  const raw = Buffer.from(original);
  const code = raw.subarray(body.instruction_offset, body.end_offset);
  const from = Buffer.from(before, "hex"), to = Buffer.from(after, "hex");
  const at = code.indexOf(from);
  assert(at >= 0 && at === code.lastIndexOf(from) && from.length === to.length);
  code.set(to, at);
  const test = cases[name];
  assert.notDeepEqual([result, writes], [test.result, test.writes]);
  exercise(raw, {[name]: {...test, result, writes}});
}

assert.equal(cases.child_stopped_partial.result, 0);
const outcomes = {active: cases.child_active_partial, skipped: {result: 0, writes: []}};
for (const [site, name, before, after, effect] of edits) {
  reject({caller, scan}[site], name, before, after, outcomes[effect]);
}
console.log("cc_run_reference", 2 * Object.keys(cases).length, "Wasm calls, full memory and", edits.length, "rejected edits");
