// Exercise the two-profile caller and ordinary same-length mutations on copies.
// Mirror the disjoint Program tables and cold memo rows from guarded_layout.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {expose} from "./expose.mjs";

const {index, digest, edits} = JSON.parse(readFileSync(0));
const original = readFileSync(process.argv[2]);
assert.equal(createHash("sha256").update(original).digest("hex"), digest);
assert.equal(index, 2568);
const keep = 0xa0000000;
const grow = 3, shrink = 4, variable = 1, limited = 2;
const array = (mode, element, count = 0) => ({kind: 5, mode, element, count});
const field = (type, next = -1, flags = 0n) => ({kind: 4, type, next, flags});
const nodes = [
  {kind: 5, first: 1}, field(4, 2), field(1, 3, 1n << 19n), field(0, 4), field(7),
  {kind: 5, first: 6}, field(1, 7), field(7),
  {kind: 5, first: -1},
];
const types = [
  {kind: 3}, {kind: 3, storage: 1}, {kind: 2}, {kind: 7, element: 0},
  {kind: 7, element: 11, length: 1}, {kind: 8, declaration: 8},
  {kind: 3, size: 1}, array(variable, 6), array(limited, 6, -1),
  array(grow, 6), array(shrink, 6),
  {kind: 8, declaration: 0}, array(grow, 11),
  {kind: 8, declaration: 5}, array(grow, 13), array(shrink, 7),
  array(grow, 9), array(0, 6), {kind: 9, flags: 1n << 31n},
  array(limited, 6), {kind: 3, mode: grow, element: 6},
];

// Each pair is [row, final memo flags]. A missing tag starts cold.
// Size codes occupy bits 0..1, image bits 2..3 and self-image bits 4..5.
const fields = [[4, 1], [0, 1], [7, 2]];
const cases = [
  ["negative", -1, 0], ["signed minimum", -(1n << 63n), 0],
  ["negative low word aliases grow", 9n - (1n << 32n), 0],
  ["one past", types.length, 0], ["wide low word aliases grow", (1n << 32n) + 9n, 0],
  ["signed maximum", (1n << 63n) - 1n, 0],
  ["non-array with grow tag", 20, 0, [[20, 4]]],
  ["scalar", 0, 0, [[0, 4]]], ["fixed array", 17, 0, [[17, 4]]],
  ["variable array", 7, 2, [[7, 8]]], ["open limited", 8, 2, [[8, 8]]],
  ["closed limited", 19, 0, [[19, 4]]],
  ["empty struct", 5, 0, [[5, 5]]], ["variable enum", 18, 2, [[18, 10]]],
  ["image struct skips padding", 11, 2, [...fields, [11, 10]]],
  ["cached image skips size", 11, 2, [], [[11, keep + 8]]],
  ["image keeps earlier size and self", 11, 2, [[11, keep + 42]], [[11, keep + 34]]],
  ["grow fixed", 9, 1, [[6, 17]]],
  ["grow fixed keeps unrelated bits", 9, 1, [[6, keep + 21]], [[6, keep + 4]]],
  ["shrink fixed skips self", 10, 1, [[6, 1]]],
  ["shrink variable skips self", 15, 0, [[7, 2]]],
  ["grow of grow", 16, 0, [[9, 19]]],
  ["self scan exits after text", 12, 0, [...fields, [11, 34]]],
  ["positive self hit skips size", 12, 0, [], [[11, keep + 32]]],
  ["guard fails then size hit", 14, 0, [[1, 2], [7, 2], [13, 18]]],
  ["negative self hit still queries size", 14, 0, [[1, 2], [7, 2], [13, keep + 18]], [[13, keep + 16]]],
];

// The proof starts with a cached class zero on element 0 and a grow
// array at index 1. It has no field nodes. A false self result adds bit 4.
const witness = ["two-row grow", 1, 1, [[0, 17]], [[0, 1]]];

// stage_class_one has a stored integer with cached false self and size
// class one. The grow query returns zero without updating either row.
const classOne = ["two-row class one", 1, 0, [], [[0, 18]]];

// The first call stores a false image reply on the fixed array.
// The second uses the returned rows, including the size and self bits.
const fixed = ["two-row fixed image", 1, 0, [[1, 21]], [[1, 17]]];

// Keep the same two rows, changing only the parent memo between
// the positive image witness and the negative input control.
const image = ["two-row image", 1, 2, [], [[1, 8]]];
const negative = ["two-row false image", 1, 0, [], [[1, 4]]];

function exercise(raw, tests, mode = null, elementStorage = 0n) {
  const small = mode !== null;
  assert(WebAssembly.validate(raw));
  const exported = expose(expose(expose(raw, index), 11, 3, "a"), 1, 3, "s");
  const module = new WebAssembly.Module(exported), imports = {};
  for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
    (imports[mod] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value;
  assert.equal(a.value, 0);
  const p = memory.grow(1) * 65536 + 31, mem = Buffer.from(memory.buffer);
  const count = small ? 2 : types.length;
  const start = p + 1001, rows = start + count * 180 + 53;
  mem.fill(0x5b, p);
  function table(offset, header, data, count) {
    mem.writeUInt32LE(header, p + offset);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(count, header + 4);
    mem.writeUInt32LE(0, header + 20);
  }
  table(16, p + 733, rows, small ? 0 : nodes.length);
  table(20, p + 830, start, count);
  if (!small) nodes.forEach(({kind, first = -1, next = -1, flags = 0n, type = -1}, i) => {
    const off = rows + i * 64;
    mem.writeBigInt64LE(flags, off + 8);
    mem.writeInt32LE(kind, off + 16);
    mem.writeInt32LE(first, off + 24);
    mem.writeInt32LE(next, off + 32);
    mem.writeInt32LE(type, off + 48);
  });
  if (small) {
    mem.fill(0, start, start + count * 180);
    mem.writeBigInt64LE(3n, start);
    mem.writeBigInt64LE(elementStorage, start + 80);
    mem.writeBigInt64LE(5n, start + 180);
    mem.writeBigInt64LE(BigInt(mode), start + 180 + 72);
  } else types.forEach(({kind, element = -1, count = 0, declaration = -1, flags = 0,
                  size = 4, mode = 0, storage = 0, length = -1}, i) => {
    const off = start + i * 180;
    const values = [kind, element, count, declaration, -1, flags, size, mode, storage, length, -1, -1];
    [0, 8, 16, 24, 32, 40, 56, 72, 80, 88, 104, 128].forEach((at, j) =>
      mem.writeBigInt64LE(BigInt(values[j]), off + at));
    mem.fill(0xff, off + 160, off + 180);
  });
  const base = Buffer.from(mem), expected = Buffer.from(mem);
  function set(entries) {
    for (const [i, flags] of entries) {
      const tag = start + i * 180 + 160;
      expected.writeInt32LE(i, tag);
      expected.writeUInt32LE(flags, tag + 4);
    }
  }
  for (const [name, key, result, writes = [], initial = []] of tests) {
    base.copy(expected);
    set(initial);
    expected.copy(mem);
    set(writes);
    for (let pass = 0; pass < 2; pass++) {
      assert.equal(x(p, BigInt(key)), BigInt(result), name);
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

exercise(original, cases);
exercise(original, [witness], grow);
exercise(original, [classOne], grow, 1n);
exercise(original, [fixed], 0);
exercise(original, [image, negative], variable);
for (const [name, at, before, after, result, writes] of edits) {
  const raw = Buffer.from(original);
  assert.equal(raw.subarray(at, at + before.length / 2).toString("hex"), before);
  assert.equal(before.length, after.length);
  Buffer.from(after, "hex").copy(raw, at);
  const mode = name === witness[0] ? grow : name === image[0] ? variable : null;
  const [, key, expected, changes = [], initial = []] = [witness, image, ...cases].find(c => c[0] === name);
  assert.notDeepEqual([expected, changes], [result, writes]);
  exercise(raw, [[name, key, result, writes, initial]], mode);
}
console.log("cc_stage_kind", index, digest, cases.length + 5, "cases twice with exact memory, aliases and stack,",
            edits.length, "changed outcomes");
