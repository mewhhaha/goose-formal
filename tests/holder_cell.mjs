// Exercise the private life_is_holder_cell body. Only add test exports.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const {index, digest, size, offset, edits} = JSON.parse(readFileSync(0));
const original = readFileSync(process.argv[2]);
assert.equal(createHash("sha256").update(original).digest("hex"), digest);
assert.equal(index, 1155);
assert.equal(offset, 1808);
assert(Number.isInteger(size) && offset + 24 <= size);
assert.deepEqual(edits.map(([,a,b]) => [a,b]), [[6,5], [63,31]]);

// List the expected members separately from the actual little-endian u64
// words, including fixtures that distinguish adjacent words.
const probes = [0, 1, 30, 31, 32, 62, 63, 64, 65, 66, 126, 127, 128, 129, 190, 191, 192,
                1n << 40n, (1n << 63n) - 1n];
const fixtures = [
  [[], []],
  [[0n], []],
  [[1n, 0n, 1n], [0, 128]],
  [[0n, 1n, 0n], [64]],
  [[0x8000000000000000n], [63]],
  [[0x0000000080000000n], [31]],
  [[0x4000000000000001n, 0x8000000000000002n], [0, 62, 65, 127]],
  [[0x8000000000000002n, 1n, 0x4000000000000003n], [1, 63, 64, 128, 129, 190]],
];

function exercise(raw, tests, cells) {
  assert(WebAssembly.validate(raw));
  let code = expose(raw, index);
  for (const [slot, name] of [[0, "s"], [1, "g"], [11, "a"]]) {
    code = expose(code, slot, 3, name);
  }
  const module = new WebAssembly.Module(code), imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error("unexpected host call " + dep.name); };
  }
  const {x, memory, s, g, a} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value, global1 = g.value;
  assert.equal(a.value, 0);
  const page = memory.grow(1) * 65536;
  const mem = Buffer.from(memory.buffer), before = Buffer.alloc(mem.length);
  const owner = page + 128, header = owner + offset, data = page + 49152;
  assert(owner + size <= data);
  for (const [words, members] of tests) {
    // The holder_bits header is inline. Leave neighboring arrays empty.
    mem.fill(0, page);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(words.length, header + 4);
    mem.writeUInt32LE(words.length, header + 8);
    words.forEach((word, i) => mem.writeBigUInt64LE(word, data + 8 * i));
    mem.copy(before);
    for (const cell of cells) {
      const label = `life_is_holder_cell(${words.length} words, ${cell})`;
      assert.equal(x(owner, BigInt(cell)), Number(members.includes(cell)), label);
      assert.equal(a.value, 0, label);
      assert.equal(s.value, stack, label);
      assert.equal(g.value, global1, label);
      assert.equal(memory.buffer, mem.buffer, label);
      assert(mem.equals(before), label);
    }
  }
  return tests.length * cells.length;
}

const runs = exercise(original, fixtures, probes);

// Apply the precise edits rejected by the encoding check in separate
// copies. The wrong shift selects word two at 64. The wrong mask
// selects bit 31 at 63. Check one lost hit and one new hit for each.
function edit([at, from, to]) {
  const copy = Buffer.from(original);
  assert.equal(copy[at], from);
  copy[at] = to;
  return copy;
}
exercise(edit(edits[0]), [
  [[1n, 0n, 1n], [64]],
  [[0n, 1n, 0n], []],
], [64]);
exercise(edit(edits[1]), [[[0x8000000000000000n], []], [[0x0000000080000000n], [63]]], [63]);
console.log("life_is_holder_cell", runs, "read-only comparisons and two word/mask edits");
