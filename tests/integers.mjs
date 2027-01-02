// Compare the compiled integer examples with independent BigInt results.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

import { expose } from "./expose.mjs";

const dir = process.argv[2];
const { function: name, wasm } = JSON.parse(readFileSync(join(dir, "receipt.json")));
const module = new WebAssembly.Module(expose(readFileSync(join(dir, "Module.wasm")), wasm.function_index));
const imports = {};
for (const item of WebAssembly.Module.imports(module)) {
  assert.equal(item.kind, "function");
  (imports[item.module] ??= {})[item.name] = () => assert.fail("an integer example called the runtime");
}
const { x: call } = new WebAssembly.Instance(module, imports).exports;

const signed = bits => ({
  low: -(1n << BigInt(bits - 1)), high: (1n << BigInt(bits - 1)) - 1n, wrap: x => BigInt.asIntN(bits, x),
});
const unsigned = bits => ({ low: 0n, high: (1n << BigInt(bits)) - 1n, wrap: x => BigInt.asUintN(bits, x) });
const [i8, i16, i32, i64] = [8, 16, 32, 64].map(signed);
const [u8, u16, u32, u64] = [8, 16, 32, 64].map(unsigned);
const bool = { low: 0n, high: 1n, wrap: BigInt };

// Parameter types, result type and exact result. "checked" results outside
// the type are excluded by the contract, so the test skips them.
const functions = {
  add_u8: [[u8, u8], u8, (a, b) => a + b],
  add_letter: [[u8], u8, a => a + 32n],
  mul_i32: [[i32, i32], i32, (a, b) => a * b, "checked"],
  negate_i32: [[i32], i32, a => -a, "checked"],
  flip_i32: [[i32], i32, a => ~a],
  sign_i32: [[i32], i32, a => (a < 0n ? -1n : 0n)],
  shift_i32: [[i32], i32, a => a * 16n],
  shift_i32_32: [[i32, i32], i32, (a, n) => a * (2n ** BigInt.asUintN(5, n))],
  shift_u8: [[u8, u8], u8, (a, n) => a << (n % 8n)],
  shift_u8_32: [[u8, i32], u8, (a, n) => a << ((n % 8n + 8n) % 8n)],
  shift_u8_4: [[u8], u8, a => a * 16n],
  shift_i64_32: [[i64, i32], i64, (a, n) => a << BigInt.asUintN(6, n)],
  to_i8: [[i64], i8, a => a, "checked"],
  to_i16: [[i64], i16, a => a, "checked"],
  i32_to_i8: [[i32], i8, a => a, "checked"],
  i32_to_i16: [[i32], i16, a => a, "checked"],
  i32_wrap_i8: [[i32], i8, a => a],
  i32_wrap_i16: [[i32], i16, a => a],
  or_i32: [[i32, i32], i32, (a, b) => a | b],
  xor_i32: [[i32, i32], i32, (a, b) => a ^ b],
  xor_i64: [[i64, i64], i64, (a, b) => a ^ b],
  and_u16: [[u16, u16], u16, (a, b) => a & b],
  or_u16: [[u16, u16], u16, (a, b) => a | b],
  xor_u16: [[u16, u16], u16, (a, b) => a ^ b],
  flip_u8: [[u8], u8, a => 255n - a],
  flip_u16: [[u16], u16, a => 65535n - a],
  add_mixed: [[i64, u8], i64, (a, b) => a + b, "checked"],
  sub_mixed: [[i64, u8], i64, (a, b) => a - b, "checked"],
  wide_bits: [[i32], u64, a => a],
  wrap_i32: [[i64], i32, a => a],
  from_i8: [[i8], i64, a => a],
  from_u16: [[u16], i32, a => a],
  from_u64: [[u64], i32, a => a, "checked"],
  to_u64: [[i32], u64, a => a, "checked"],
  to_u32: [[i32], u32, a => a, "checked"],
  from_u32: [[u32], i32, a => a, "checked"],
  bits_u32: [[i32], u32, a => a],
  bits_i32: [[u32], i32, a => a],
  packed_u32: [[u32], bool, a => a === 4n],
  packed_u8: [[u8], bool, a => a === 4n],
  packed_u16: [[u16], bool, a => a === 4n],
  packed_high_u16: [[u16], bool, a => a === 32769n],
  packed_shift_u8: [[u8], u8, a => a << (-5n & 7n)],
  packed_shift_u32: [[u32], u32, a => a << (-5n & 31n)],
  packed_shift_i64: [[i64], i64, a => a << (-5n & 63n)],
  same_i8: [[i8, i8], bool, (a, b) => a === b],
  is_two: [[i8], bool, a => a === 2n],
  same_i16: [[i16, i16], bool, (a, b) => a === b],
  below_i16: [[i16, i16], bool, (a, b) => a < b],
  reach_i16: [[i16, i16], bool, (a, b) => a >= b],
  negative_i16: [[i16], bool, a => a < 0n],
  other_u16: [[u16, u16], bool, (a, b) => a !== b],
  below_u16: [[u16, u16], bool, (a, b) => a < b],
  above_mixed: [[i16, i64], bool, (a, b) => a > b],
  below_mixed: [[i32, i64], bool, (a, b) => a < b],
  equal_mixed: [[i64, u16], bool, (a, b) => a === b],
  at_most_minus: [[i32], bool, a => a <= -2n],
  below_minus: [[i32], bool, a => a < -2147483648n],
  above_minus: [[i32], bool, a => a > -70000n],
  over_minus_one: [[i32], bool, a => a > -1n],
  to_minus_one: [[i32], bool, a => a <= -1n],
  under_minus_one: [[i32], bool, a => a < -1n],
  at_least_minus: [[i32], bool, a => a >= -5n],
  at_least_minus_one: [[i32], bool, a => a >= -1n],
  at_least_minus_64: [[i32], bool, a => a >= -64n],
  at_least_lowest: [[i32], bool, a => a >= -2147483648n],
};

const [types, result, exact, checked] = functions[name];
const interesting = [];
for (const at of [0n, 2n, 32n, 1n << 7n, 1n << 8n, 1n << 15n, 1n << 16n, 1n << 31n, 1n << 32n, 1n << 63n, 1n << 64n, 70000n])
  for (const near of [-2n, -1n, 0n, 1n]) interesting.push(at + near, -at + near);
const narrow32 = ["i32_to_i8", "i32_to_i16", "i32_wrap_i8", "i32_wrap_i16"].includes(name);
if (name === "shift_u8" || name === "shift_u8_4" || name === "to_i8" || name === "to_i16" || narrow32)
  for (let x = result.low; x <= result.high; x++) interesting.push(x);
if (narrow32 && !checked) {
  // Reach each low-bit pattern again with high bits from both ends of i32.
  for (let x = 0n; x <= result.high - result.low; x++) interesting.push(i32.low + x, i32.high - x);
}
if (["to_u32", "from_u32", "bits_u32", "bits_i32"].includes(name)) {
  // Vary each bit on its own and with all the other bits set.
  for (let i = 0n; i < 32n; i++) interesting.push(types[0].wrap(1n << i), types[0].wrap(~(1n << i)));
}
if (name === "shift_u8_32") {
  // All byte inputs and each residue at both signed endpoints and around zero.
  for (let x = 0n; x <= 255n; x++) interesting.push(x, -x);
  for (let n = 0n; n < 8n; n++) interesting.push(i32.low + n, i32.high - n);
}
if (name === "packed_high_u16")
  for (let x = 0n; x <= u16.high; x++) interesting.push(x);
if (["packed_u8", "packed_u16", "packed_u32"].includes(name)) interesting.push(3n, 4n, 5n);
if (["and_u16", "or_u16", "xor_u16"].includes(name)) {
  interesting.push(0x5555n, 0xaaaan);
  for (let i = 0n; i < 16n; ++i) interesting.push(1n << i, 65535n - (1n << i));
}
if (name === "packed_shift_u8")
  for (let x = 0n; x < 256n; ++x) interesting.push(x);
if (name === "packed_shift_u32" || name === "packed_shift_i64")
  for (let x = 0n; x < 32n; ++x) interesting.push(x, types[0].low + x, types[0].high - x);
if (name === "at_least_minus") interesting.push(-6n, -5n, -4n);
if (name === "at_least_minus_64") interesting.push(-65n, -64n, -63n);
if (name === "shift_i32_32") {
  // All counts modulo 32 at both signed endpoints and on either side of zero.
  for (let n = 0n; n < 32n; n++) {
    const bit = 1n << n;
    interesting.push(i32.low + n, i32.high - n, n, n - 32n, bit, -bit);
  }
}
if (name === "shift_i64_32")
  for (let x = 63n; x <= 65n; x++) interesting.push(x, -x);
if (name === "mul_i32") {
  // Around sqrt(INT32_MAX) and the asymmetric signed endpoint.
  for (const x of [46340n, 46341n, 1n << 30n]) interesting.push(x, -x);
}
const values = types.map(t => [...new Set(interesting)].filter(x => x >= t.low && x <= t.high));
let count = 0;
for (const a of values[0]) {
  for (const b of values[1] ?? [undefined]) {
    const args = b === undefined ? [a] : [a, b];
    const answer = BigInt(exact(...args));
    if (checked && (answer < result.low || answer > result.high)) continue;
    const passed = args.map((x, i) => (types[i] === i64 || types[i] === u64 ? BigInt.asIntN(64, x) : Number(x)));
    const raw = BigInt(call(...passed));
    // Check the whole i32 slot for a narrow result, including the extension bits.
    const actual = [u8, u16, i8, i16].includes(result) ? raw : result.wrap(raw);
    assert.equal(actual, result.wrap(answer), `${name}(${args})`);
    count++;
  }
}
assert(count > 2);
console.log(`${name}: ${count} results match`);
if (narrow32 && checked) {
  // Release code wraps outside the proof contract. Check those observations separately.
  for (const x of [i32.low, result.low - 1n, result.high + 1n, i32.high])
    assert.equal(BigInt(call(Number(x))), result.wrap(x), `${name}(${x}) outside its contract`);
  console.log(`${name}: 4 out-of-range release results wrap`);
}

if (name === "to_u32" || name === "from_u32") {
  // A set sign bit lies outside the exact contract in either direction.
  for (const word of [1n << 31n, (1n << 31n) + 1n, u32.high - 1n, u32.high])
    assert.equal(BigInt(call(Number(word))), i32.wrap(word), `${name}(${word}) in release`);
  console.log(`${name}: 4 out-of-range release results preserve the bits`);
}
