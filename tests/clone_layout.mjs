// Expose the one private entry while keeping all recursive calls linked.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const [path, dir] = process.argv.slice(2);
const {body, wasm_sha256, cases} = JSON.parse(readFileSync(0));
const raw = readFileSync(path);
assert.equal(createHash("sha256").update(raw).digest("hex"), wasm_sha256);
const types = readFileSync(join(dir, "types.bin"));
const nodes = readFileSync(join(dir, "nodes.bin"));

function exercise(wasm, scenarios) {
  const mod = new WebAssembly.Module(expose(expose(expose(wasm, body.function_index), 11, 3, "a"), 1, 3, "s"));
  const imports = {};
  for (const dep of WebAssembly.Module.imports(mod)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(mod, imports).exports;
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
    for (const [i, tag, flags, frame, width] of changes) {
      const at = start + 180 * i;
      expected.writeInt32LE(tag, at + 160);
      expected.writeUInt32LE(flags, at + 164);
      expected.writeBigInt64LE(BigInt(frame), at + 168);
      expected.writeInt32LE(width, at + 176);
    }
  }
  let count = 0;
  for (const [name, {initial, actions}] of Object.entries(scenarios)) {
    baseline.copy(expected);
    update(initial);
    expected.copy(mem);
    for (const {key, depth, result, writes} of actions) {
      update(writes);
      for (let pass = 0; pass < 2; pass++) {
        assert.equal(x(p, BigInt(key), BigInt(depth)), result, "wrong result " + name);
        assert.equal(a.value, 0);
        assert.equal(s.value, stack);
        assert.equal(memory.buffer, mem.buffer);
        if (!mem.equals(expected)) {
          // Identify exactly an extra true clone entry, with every
          // other byte equal, for the two publication mutations.
          if (result && BigInt(depth) > 0n) {
            const at = start + 180 * Number(key) + 164;
            expected.writeUInt32LE((expected.readUInt32LE(at) | (2 << 18)) >>> 0, at);
            if (mem.equals(expected)) assert.fail("cached deep result " + name);
          }
          const offset = mem.findIndex((v, i) => v !== expected[i]) - start;
          assert.fail(`wrong write ${name} at byte ${offset}, depth ${depth}`);
        }
        ++count;
      }
    }
  }
  return count;
}

const count = exercise(raw, cases);
let rejected = 0;
function edit(pattern, replacement, fixtures, failure) {
  const before = Buffer.from(pattern, "hex"), after = Buffer.from(replacement, "hex");
  assert.equal(before.length, after.length);
  const code = raw.subarray(body.instruction_offset, body.end_offset);
  let at = code.indexOf(before);
  for (const name of fixtures) {
    assert(at >= 0, name);
    const changed = Buffer.from(raw);
    after.copy(changed, body.instruction_offset + at);
    assert(WebAssembly.validate(changed));
    // A trap or malformed module must never count as detecting a changed answer.
    assert.throws(() => exercise(changed, {[name]: cases[name]}),
      {name: "AssertionError", message: new RegExp("^" + failure + " " + name)});
    ++rejected;
    at = code.indexOf(before, at + before.length);
  }
  assert.equal(at, -1, pattern);
}

// Enable the ordinary and image setters at nonzero depth. The first
// fixture asks a scalar at depth 65 via a fixed array at depth 64.
edit("20024200520d00024002402006", "20024200510d00024002402006", ["increment_array"], "cached deep result");
edit("20024200520d0020002104", "20024200510d0020002104", ["image"], "cached deep result");
edit("411276410371", "411076410371", ["false_hit"], "wrong result");
edit("200242c000570d00", "200242c000530d00", ["cutoff"], "wrong result");
edit("4280802083420051", "4280801083420051", ["skip"], "wrong result");
// One distinct copy per recursive call, leaving the other depths intact.
edit("200242017c10", "200242007c10",
  ["increment_array", "increment_struct", "increment_enum", "increment_tuple"], "wrong result");
console.log("cc_needs_clone", body.function_index, count, "Wasm calls, full memory,", rejected, "rejected edits");
