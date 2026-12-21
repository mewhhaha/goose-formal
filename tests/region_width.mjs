// Expose the private entry only. Recursion and the image and size queries
// call the original optimized functions in the same Wasm module.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const [path, dir] = process.argv.slice(2);
const {body, wasm_sha256, plans} = JSON.parse(readFileSync(0));
const original = readFileSync(path);
assert.equal(createHash("sha256").update(original).digest("hex"), wasm_sha256);
const types = readFileSync(join(dir, "types.bin"));
const nodes = readFileSync(join(dir, "nodes.bin"));

function exercise(wasm) {
  const code = expose(expose(expose(wasm, body.function_index), 11, 3, "a"), 1, 3, "s");
  const module = new WebAssembly.Module(code);
  const imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value;
  assert.equal(a.value, 0);
  const p = memory.grow(Math.ceil((types.length + nodes.length + 2048) / 65536)) * 65536 + 31;
  const mem = Buffer.from(memory.buffer);
  mem.fill(0x5b, p);
  const start = p + 1001;
  function table(offset, header, data, rows, stride) {
    mem.writeUInt32LE(header, p + offset);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(rows.length / stride, header + 4);
    mem.writeUInt32LE(0, header + 20);
    rows.copy(mem, data);
  }
  table(16, p + 733, start + types.length + 53, nodes, 64);
  table(20, p + 830, start, types, 180);
  const baseline = Buffer.from(mem);
  const expected = Buffer.from(mem);
  function update(changes) {
    for (const [i, tag, flags, width] of changes) {
      const at = start + 180 * i;
      expected.writeInt32LE(tag, at + 160);
      expected.writeUInt32LE(flags, at + 164);
      expected.writeInt32LE(width, at + 176);
    }
  }

  let count = 0;
  for (const {initial, steps} of plans) {
    baseline.copy(expected);
    update(initial);
    expected.copy(mem);
    for (const [key, answer, writes] of steps) {
      update(writes);
      assert.equal(x(p, BigInt(key)), BigInt(answer), "wrong width for " + key);
      assert.equal(a.value, 0);
      assert.equal(s.value, stack);
      assert.equal(mem.buffer, memory.buffer);
      if (!mem.equals(expected)) {
        const offset = mem.findIndex((v, i) => v !== expected[i]) - start;
        assert.fail(`query ${key} changed unexpected type byte ${offset}`);
      }
      count++;
    }
  }
  return count;
}

const count = exercise(original);
// Change only the width store's destination (to the frame cache), then
// separately set bit 21 instead of 20. A trap or wrong answer cannot pass.
for (const [oldCode, newCode, firstDifference] of [
  ["41b0016a410410fd1721072003a7", "41a8016a410410fd1721072003a7", 168],
  ["428080c000a772", "4280808001a772", 166],
]) {
  const changed = Buffer.from(original);
  const instructions = changed.subarray(body.instruction_offset, body.end_offset);
  const from = Buffer.from(oldCode, "hex"), to = Buffer.from(newCode, "hex");
  const offset = instructions.indexOf(from);
  assert(offset >= 0 && offset === instructions.lastIndexOf(from) && from.length === to.length);
  instructions.set(to, offset);
  assert.throws(() => exercise(changed), {
    name: "AssertionError", message: "query 0 changed unexpected type byte " + firstDifference,
  });
}
console.log("cc_region_width", count, "Wasm calls with full memory comparisons, rejected two cache edits");
