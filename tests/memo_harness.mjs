// Run one private query on the type and field tables of a layout memo. Every
// call compares the whole memory, so an extra or missing cache write fails.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {expose} from "./expose.mjs";

const TYPE = 180, NODE = 64;

export function load(path) {
  const data = JSON.parse(readFileSync(0));
  const original = readFileSync(path);
  assert.equal(createHash("sha256").update(original).digest("hex"), data.digest);
  return {...data, original};
}

// Tests are [name, key, result, writes, initial]. Both lists hold
// [row, memo flags, tag = row, cached width, cached frame size]. A row with
// no entry starts cold, and a missing number leaves its cache alone.
// With recompute, reset all four memo fields in the actual returned
// memory after the warm lookup, then require exactly the first result.
export function exercise(raw, index, types, nodes, tests, calls = 2) {
  assert(WebAssembly.validate(raw));
  const module = new WebAssembly.Module(expose(expose(expose(raw, index), 11, 3, "a"), 1, 3, "s"));
  const imports = {};
  for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
    (imports[mod] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value;
  assert.equal(a.value, 0);
  const p = memory.grow(1) * 65536 + 31, mem = Buffer.from(memory.buffer);
  const start = p + 1001, rows = start + types.length * TYPE + 53;
  mem.fill(0x5b, p);
  for (const [offset, header, data, count] of [[16, p + 733, rows, nodes.length], [20, p + 830, start, types.length]]) {
    mem.writeUInt32LE(header, p + offset);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(count, header + 4);
    mem.writeUInt32LE(0, header + 20);
  }
  nodes.forEach(({kind, first = -1, next = -1, flags = 0n, type = -1}, i) => {
    const at = rows + i * NODE;
    mem.writeBigInt64LE(flags, at + 8);
    for (const [offset, value] of [[16, kind], [24, first], [32, next], [48, type]]) mem.writeInt32LE(value, at + offset);
  });
  types.forEach(({kind, element = -1, count = 0, declaration = -1, first = -1, flags = 0,
                  size = 4, mode = 0, storage = 0, length = -1, pool = -1, tail = -1}, i) => {
    const at = start + i * TYPE;
    const values = [kind, element, count, declaration, first, flags, size, mode, storage, length, pool, tail];
    [0, 8, 16, 24, 32, 40, 56, 72, 80, 88, 104, 128].forEach((offset, j) =>
      mem.writeBigInt64LE(BigInt(values[j]), at + offset));
    mem.fill(0xff, at + 160, at + TYPE);
  });
  const base = Buffer.from(mem), expected = Buffer.from(mem);
  // JSON has no undefined, so a missing width or size also comes as null.
  function set(entries) {
    for (const [i, flags, tag = i, width, frame] of entries) {
      const at = start + i * TYPE + 160;
      expected.writeInt32LE(tag, at);
      expected.writeUInt32LE(flags, at + 4);
      if (frame != null) expected.writeBigInt64LE(BigInt(frame), at + 8);
      if (width != null) expected.writeInt32LE(width, at + 16);
    }
  }
  for (const [name, key, result, writes = [], initial = [], recompute = false] of tests) {
    base.copy(expected);
    set(initial);
    expected.copy(mem);
    set(writes);
    // The repeated call must hit the cache and leave every byte alone.
    for (let pass = 0; pass < calls + Number(recompute); pass++) {
      if (pass === calls) {
        for (let i = 0; i < types.length; i++) {
          const at = start + i * TYPE;
          mem.fill(0, at + 160, at + TYPE);
        }
      }
      assert.equal(BigInt(x(p, BigInt(key))), BigInt(result), name);
      assert.equal(memory.buffer, mem.buffer);
      assert.equal(a.value, 0);
      assert.equal(s.value, stack);
      if (!mem.equals(expected)) {
        const at = mem.findIndex((v, i) => v !== expected[i]);
        assert.fail(`${name}: offset ${at - start}, expected ${expected[at]}, saw ${mem[at]}`);
      }
    }
  }
}

// An edit names the case it changes. It must give the stated different
// answer or writes, so a trap never counts as a detected change. A wrong
// cache write can change the repeated answer, so only call it once.
export function altered(original, index, types, nodes, cases, edits) {
  for (const [name, at, before, after, result, writes] of edits) {
    const raw = Buffer.from(original);
    assert.equal(raw.subarray(at, at + before.length / 2).toString("hex"), before);
    assert.equal(before.length, after.length);
    Buffer.from(after, "hex").copy(raw, at);
    const [, key, expected, changes = [], initial = []] = cases.find(c => c[0] === name);
    assert.notDeepEqual([expected, changes], [result, writes]);
    exercise(raw, index, types, nodes, [[name, key, result, writes, initial]], 1);
  }
}
