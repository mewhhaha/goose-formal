// Exercise the complete optimized body against a full distance matrix. The
// matrix keeps every row and does not rely on the scratch rotation algorithm.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { expose } from "./expose.mjs";

const width = 65 * 8, size = 6 * width;
const lower = b => 65 <= b && b <= 90 ? b + 32 : b;
const slice = (p, xs) => BigInt(xs.length) << 32n | BigInt(p);
function expected(a, b, limit) {
  const m = a.length, n = b.length;
  const miss = limit + 1n;
  if (!m || !n || m > 64 || n > 64 || Math.abs(m - n) > limit) return {value: miss};
  const d = [Array.from({length: n + 1}, (_, j) => j)];
  for (let i = 1; i <= m; ++i) {
    d[i] = [i];
    for (let j = 1; j <= n; ++j) {
      const cost = Number(lower(a[i - 1]) !== lower(b[j - 1]));
      const swap = i > 1 && j > 1 && lower(a[i - 1]) === lower(b[j - 2])
        && lower(a[i - 2]) === lower(b[j - 1]);
      d[i][j] = Math.min(d[i - 1][j] + 1, d[i][j - 1] + 1,
        d[i - 1][j - 1] + cost, swap ? d[i - 2][j - 2] + 1 : Infinity);
    }
    // A cutoff exits before copying either row.
    if (Math.min(...d[i]) > limit) {
      return {value: miss, rows: [d[Math.max(0, i - 2)], d[i - 1], d[i]]};
    }
  }
  return {value: BigInt(d[m][n]), rows: [d[m - 1], d[m], d[m]]};
}

function instance(bytes) {
  const mod = new WebAssembly.Module(bytes), imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  imports.goose.abort = (_p, _n, line) => { throw Error("abort " + line); };
  const {memory, s, g, l, a: aliases, x, y} = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536, base = page + 256;
  const mem = Buffer.from(memory.buffer);
  const original = Buffer.from(mem.subarray(0, page));
  s.value = base;
  l.value = base + size;
  const saved = g.value;
  assert.equal(aliases.value, 0);
  function check(left, right, limit) {
    const a = Buffer.from(left), b = Buffer.from(right);
    const p = page + 13, q = base + size + 27;
    mem.fill(0xa5, page);
    mem.set(a, p);
    mem.set(b, q);
    const want = Buffer.from(mem.subarray(page));
    const {value, rows} = expected(a, b, limit);
    if (rows) {
      want.fill(0, base - page, base - page + size);
      rows.forEach((xs, r) => xs.forEach((v, j) => {
        want.writeBigInt64LE(BigInt(v), base - page + r * width + j * 8);
      }));
    }
    const result = x(slice(p, a), slice(q, b), limit);
    assert.equal(s.value, base);
    assert.equal(g.value, saved);
    assert.equal(aliases.value, 0);
    assert.equal(l.value, base + size);
    assert.equal(memory.buffer, mem.buffer);
    assert(mem.subarray(0, page).equals(original));
    return result === value && mem.subarray(page).equals(want);
  }
  function short() {
    l.value -= 1;
    const before = Buffer.from(mem);
    assert.throws(() => x(slice(page, "a"), slice(page, "a"), 1n), /^Error: abort 3503$/);
    assert(mem.equals(before));
    assert.equal(s.value, base);
    assert.equal(g.value, saved);
    assert.equal(aliases.value, 0);
  }
  return {check, short, lower: y};
}

// Only add exports. All changed programs below have the same encoded length,
// signatures and locals as the original and must still compile and execute.
export function diagnosticDistance(bytes, wasm) {
  const offset = wasm?.instruction_offset ?? 1502916;
  if (wasm) {
    assert.deepEqual(wasm.flags, ["--library", "-O2"]);
    assert.equal(wasm.function_index, 595);
    assert.equal(wasm.end_offset, offset + 1979);
    assert.equal(wasm.scratch_bytes, size);
    assert.equal(wasm.frame_limits, 1);
  }
  const body = bytes.subarray(offset, offset + 1979);
  bytes = expose(expose(bytes, 595), 594, 0, "y");
  for (const [i, name] of [[0, "s"], [1, "g"], [10, "l"], [11, "a"]]) bytes = expose(bytes, i, 3, name);
  const start = bytes.indexOf(body);
  assert(start > 0 && bytes.lastIndexOf(body) === start);
  const max = "x".repeat(64), edge = "a".repeat(62);
  const lowest = -(1n << 63n), highest = (1n << 63n) - 1n;
  const cases = [
    ["", "", 0n], ["", "Hi", 3n], ["no", "", 3n], [max + "y", "x", 65n], [max, max + "x", 1n],
    ["x", "x", -1n], ["z", max, 62n], [max, "z", 63n], ["z", max, 63n], ["A", "a", 0n],
    ["GoOsE", "gOoSe", 0n], ["Ab", "BA", 1n], ["Xab", "Xba", 2n], ["aab", "aba", 1n],
    ["ca", "abc", 3n], ["kitten", "sitting", 3n], ["sits", "kitten", 2n],
    ["xx", "yy", 0n], ["abxx", "abyy", 0n], ["abxx", "abyy", 1n], ["a", "ba", 1n],
    [max, max.toUpperCase(), 0n], [max, "z".repeat(64), 63n], [max, "w".repeat(64), 64n],
    [edge + "bC", edge + "cB", 1n], ["bc" + edge, "Cb" + edge, 1n],
    [[0, 255, 128, 65], [0, 255, 128, 97], 0n], ["Z", "z", highest],
    ["", "", highest - 1n], [max + "y", max, highest - 1n], ["x", "x", lowest],
    [max, max, lowest], [max, max + "y", lowest], [max, max.toUpperCase(), highest]
  ];
  const original = instance(bytes);
  for (let i = 0; i < 256; ++i) {
    assert.equal(original.lower(i), lower(i));
    cases.push([[i], [lower(i)], 0n], [[i, i ^ 0x80], [i ^ 0x80, i], 1n]);
  }
  for (const item of cases) assert(original.check(...item), JSON.stringify(item, (_, x) => typeof x === "bigint" ? Number(x) : x));
  original.short();

  const variants = [
    ["prev aliases prev2[64]", [[88, 0x88, 0x80]]],
    ["initialize prev with stride 4", [[700, 3, 2]]],
    ["read curr as prev", [[1237, 25, 24], [1293, 25, 24]]],
    ["prev2[j-1] on transposition", [[1584, 2, 1], [1640, 2, 1]]],
    ["write curr with stride 4", [[1694, 3, 2]]],
    ["cut off on equality", [[1747, 0x57, 0x53]]],
    ["copy curr into prev2", [[1826, 24, 25]]],
    ["return prev[n/2]", [[1952, 3, 2]]]
  ];
  for (const [name, edits] of variants) {
    for (const [offset, old, changed] of edits) {
      assert.equal(bytes[start + offset], old, name);
      bytes[start + offset] = changed;
    }
    const mutant = instance(bytes);
    for (const [offset, old] of edits) bytes[start + offset] = old;
    assert(cases.some(args => !mutant.check(...args)), "survived " + name);
  }
  console.log("diag_edit_distance", cases.length, "whole-frame cases, 256 helper inputs, short frame and",
    variants.length, "changed programs detected");
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  diagnosticDistance(readFileSync(0));
}
