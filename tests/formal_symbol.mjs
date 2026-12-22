// Standard Wasm controls for the signed threshold and life_watch_decode_lsym.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const threshold = -1000000n;

// The decoder uses i64. Check the same signed LEB in i32 independently.
// (e) -> (e >_s -1000000, -1000000 - e), including modular subtraction.
function arithmetic(bits, type, constant, gt, sub) {
  const literal = [constant, 0xc0, 0xfb, 0x42];
  const body = [0, 0x20, 0, ...literal, gt, ...literal, 0x20, 0, sub, 0x0b];
  const module = new WebAssembly.Module(Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, 7, 1, 0x60, 1, type, 2, 0x7f, type,
    3, 2, 1, 0,
    7, 5, 1, 1, 120, 0, 0,
    10, body.length + 2, 1, body.length, ...body,
  ]));
  const { x } = new WebAssembly.Instance(module).exports;
  const sign = 1n << BigInt(bits - 1);
  const last = sign + threshold; // threshold - last is the signed minimum.
  for (const e of [-sign, threshold - 1n, threshold, threshold + 1n, -1n, 0n, last, last + 1n, sign - 1n]) {
    const [greater, difference] = x(bits === 32 ? Number(e) : e);
    assert.equal(greater, Number(e > threshold));
    assert.equal(BigInt(difference), BigInt.asIntN(bits, threshold - e));
  }
}

arithmetic(32, 0x7f, 0x41, 0x4a, 0x6b);
arithmetic(64, 0x7e, 0x42, 0x55, 0x7d);

const raw = readFileSync(process.argv[2]);
const index = Number(process.argv[3]);
assert(Number.isSafeInteger(index) && index >= 0);
const mod = new WebAssembly.Module(expose(expose(expose(raw, index), 11, 3, "a"), 1, 3, "s"));
const imports = {};
const abort = Error("bounds abort");
for (const { module, name } of WebAssembly.Module.imports(mod)) {
  (imports[module] ??= {})[name] = () => {
    if (module === "goose" && name === "abort") throw abort;
    throw Error("unexpected import " + module + "." + name);
  };
}
const { x: decode, a, s, memory } = new WebAssembly.Instance(mod, imports).exports;
const stack = s.value;
assert.equal(a.value, 0);
const p = memory.grow(1) * 65536 + 32, header = p + 512, data = header + 64;
const mem = Buffer.from(memory.buffer), before = Buffer.alloc(mem.length);
let valid = 0, invalid = 0;

function check(rows, fn, base, e, expected) {
  mem.fill(0x56, p);
  mem.writeUInt32LE(header, p + 16);
  mem.writeUInt32LE(data, header);
  mem.writeUInt32LE(rows.length, header + 4);
  mem.writeUInt32LE(0, header + 20);
  rows.forEach(([first, next, symbol], i) => {
    mem.writeInt32LE(first, data + 64 * i + 24);
    mem.writeInt32LE(next, data + 64 * i + 32);
    mem.writeInt32LE(symbol, data + 64 * i + 52);
  });
  mem.copy(before);
  const call = () => decode(p, base, fn, e);
  const label = `fn=${fn}, base=${base}, e=${e}`;
  if (expected === null) {
    assert.throws(call, error => error === abort, label);
    invalid++;
  } else {
    assert.equal(call(), expected, label);
    valid++;
  }
  assert.equal(s.value, stack);
  assert.equal(a.value, 0);
  assert.equal(memory.buffer, mem.buffer);
  assert(mem.equals(before), "memory changed for " + label);
}

const min = -(1n << 63n), max = (1n << 63n) - 1n;
const lo = -(2 ** 31), hi = 2 ** 31 - 1;
// Direct and local identifiers must not read the function or any row.
for (const e of [0n, 1n, 2147483647n, 1n << 32n, max]) check([], min, max, e, e);
for (const [base, e] of [[0n, -1n], [7n, -1n], [7n, -2n], [7n, -999999n],
                         [max, -1n], [max - 999998n, -999999n], [min, -999999n]]) {
  check([], min, base, e, base + (-1n - e));
}

// Node 3 starts at 2. Follow 2 -> 4 -> 1 -> 0, keeping the final next unread.
const path = [[-1, -1, -43], [-1, 0, 62], [-1, 4, hi], [2, -1, 91], [-1, 1, lo]];
check(path, 3n, 0n, -1n, 0n);
for (const [n, value] of [hi, lo, 62, -43].entries()) {
  check(path, 3n, max, threshold - BigInt(n), BigInt(value));
}
// Truncating the wide function index to i32 would incorrectly select node 3.
for (const fn of [-1n, 5n, (1n << 32n) + 3n, max, min]) check(path, fn, 0n, threshold, null);
for (const bad of [lo, -1, path.length, hi]) {
  const first = structuredClone(path);
  first[3][0] = bad;
  check(first, 3n, 0n, threshold, null);
  const next = structuredClone(path);
  next[2][1] = bad;
  check(next, 3n, 0n, threshold, BigInt(hi));
  check(next, 3n, 0n, threshold - 1n, null);
  check(next, 3n, 0n, threshold - 2n, null);
}
for (const e of [threshold - 4n, -2147483648n, min]) check(path, 3n, 0n, e, null);
// A count can end before an invalid link or revisit the same row.
// The last case succeeds in standard Wasm beyond the one-row proof budget.
check([[0, 1, 7]], 0n, 0n, threshold, 7n);
check([[0, -1, 7]], 0n, 0n, threshold - 1n, null);
check([[0, 0, 7]], 0n, 0n, threshold - 1n, 7n);
check([[0, 0, 7]], 0n, 0n, threshold - 2n, 7n);
// Follow 0 -> 2 -> 1. The invalid link at 1 matters only on the next hop.
const scattered = [[0, 2, 3], [0, 3, 8], [0, 1, 4]];
check(scattered, 0n, 0n, threshold - 2n, 8n);
check(scattered, 0n, 0n, threshold - 3n, null);
// Wasm wraps here. The signed local addition lies outside the entry condition.
check([], min, max, -2n, min);
console.log("life_watch_decode_lsym", index, valid, "results and", invalid, "bounds aborts, full memory unchanged");
