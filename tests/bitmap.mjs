// Positive runs exercise the private body and resolver. Only exports change.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const {size, scans, wasm_sha256} = JSON.parse(readFileSync(0));
const original = readFileSync(process.argv[2]);
assert.equal(createHash("sha256").update(original).digest("hex"), wasm_sha256);

// The runtime does not check consistency. Reject stale test fixtures before
// calling it, including set bits past the final (possibly partial) group.
function consistent(data, groups) {
  if (groups.length !== Math.ceil(data.length / 64)) return false;
  return groups.every((group, i) => {
    for (let j = 0; j < 64; j++) {
      const set = Boolean((group >> BigInt(j)) & 1n);
      if (set !== Boolean(data[64 * i + j])) return false;
    }
    return true;
  });
}
assert(!consistent([0n, 1n], [0n]));  // missing
assert(!consistent([0n, 1n], [3n]));  // stale
assert(!consistent([0n, 1n], [6n]));  // padding
assert(!consistent([1n], []));
assert(!consistent([1n], [1n, 0n]));

// Each fixture gives the word count and the eligible cells in ascending
// order. The oracle only needs the latter, without shifts, masks or a summary.
const fixtures = [
  [0, []], [1, []], [1, Array.from({length: 64}, (_, i) => i)],
  [2, [0, 62, 63, 64, 65, 127]],
  [64, [4032, 4095]],                          // summary bit 63
  [65, [0, 63, 64, 4094, 4095, 4096, 4159]], // adjacent full and partial groups
  [66, [63, 4096, 4223]],
  [192, []],                                   // skip groups through exhaustion
  [195, [0, 1, 12421, 12479]],                 // two empty middle groups, then a hit
];

function exercise(wasm, {name, index, bits, words}) {
  const code = expose(expose(wasm, 11, 3, "a"), index);
  const module = new WebAssembly.Module(code);
  const imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const api = new WebAssembly.Instance(module, imports).exports;
  assert.equal(api.a.value, 0);
  const page = api.memory.grow(1) * 65536;
  const bytes = Buffer.from(api.memory.buffer, page, 65536);

  function table(header, start, values) {
    bytes.writeUInt32LE(page + start, header);
    bytes.writeUInt32LE(values.length, header + 4);
    bytes.writeUInt32LE(values.length, header + 8);
    values.forEach((value, i) => bytes.writeBigUInt64LE(value, start + 8 * i));
  }

  let runs = 0;
  for (const [length, cells] of fixtures) {
    const data = Array(length).fill(0n);
    const groups = Array(Math.ceil(length / 64)).fill(0n);
    for (const cell of cells) {
      const word = Math.floor(cell / 64);
      data[word] |= 1n << BigInt(cell % 64);
      groups[Math.floor(word / 64)] |= 1n << BigInt(word % 64);
    }
    assert(consistent(data, groups));
    // Separate allocations in both orders. Leave the other pairs empty, so
    // selecting a neighboring header cannot return the same series of cells.
    for (const [owner, low, high] of [[32, 16384, 49152], [101, 49155, 16387]]) {
      assert(owner + size <= Math.min(low, high));
      assert(low + data.length * 8 <= high || high + groups.length * 8 <= low);
      bytes.fill(0);
      table(owner + bits, low, data);
      table(owner + words, high, groups);
      const before = Buffer.from(bytes);
      function compare(after) {
        const expected = BigInt(cells.find(cell => cell > after) ?? -1);
        const result = api.x(page + owner, after);
        assert.equal(result, expected, `${name}(${length} words, after ${after})`);
        assert.equal(api.a.value, 0);
        runs++;
      }
      // Every possible starting position, then beyond the end and the
      // greatest signed after for which after + 1 is representable.
      for (let after = -1; after <= length * 64; after++) compare(BigInt(after));
      compare(1n << 40n);
      compare((1n << 63n) - 2n);
      assert.equal(api.memory.buffer, bytes.buffer);
      assert(bytes.equals(before));
    }
  }
  return runs;
}

// Negative controls. Redirect one length load to a different, empty array
// header in a copy. The original field offset is a two-byte signed LEB.
function wrongHeader(scan, field, occurrence, other) {
  const code = Buffer.from(original);
  const body = code.subarray(scan.start, scan.end);
  function address(offset) {
    assert(offset >= 64 && offset < 8192);
    // i32.const offset, i32.add, i32.const 24
    return Buffer.from([0x41, 128 | (offset & 127), offset >> 7, 0x6a, 0x41, 24]);
  }
  let pos = -1;
  for (let i = 0; i <= occurrence; i++) {
    pos = body.indexOf(address(scan[field]), pos + 1);
    assert(pos >= 0);
  }
  body.set(address(other[field]), pos);
  return code;
}

assert.equal(scans.length, 3);
for (const [i, scan] of scans.entries()) {
  const runs = exercise(original, scan);
  const other = scans[(i + 1) % scans.length];
  // First data bound, first summary bound, and the bound after advancing.
  for (const [field, occurrence, expected] of [["bits", 0, 0n], ["words", 0, 4032n], ["words", 2, 4096n]]) {
    const changed = wrongHeader(scan, field, occurrence, other);
    assert.throws(() => exercise(changed, scan), {name: "AssertionError", actual: -1n, expected});
  }
  console.log(scan.name, runs, "read-only Wasm comparisons, rejected three changed loads");
}
