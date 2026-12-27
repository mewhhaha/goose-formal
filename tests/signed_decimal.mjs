// Observe cc_number's output in a flat byte buffer with room for the longest i64.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { checkCapacity, decimalWriter } from "./decimal_writer.mjs";

const raw = readFileSync(0);
const index = Number(process.argv[2]);
const start = Number(process.argv[3]);
const min = -(1n << 63n), max = -min - 1n;

function writer(bytes) {
  const check = decimalWriter(bytes, index, 72);
  return (value, prefix, digits, room) => {
    assert(value >= min && value <= max);
    check(value, prefix, digits, undefined, room);
  };
}

const values = new Set([min, min + 1n, -1n, 0n, 1n, max - 1n, max]);
for (let power = 1n; power <= max; power *= 10n) {
  for (const delta of [-1n, 0n, 1n]) {
    values.add(power + delta);
    values.add(-power - delta);
  }
}
assert.equal(values.size, 117);
checkCapacity("cc_number", values, writer(raw));

// Require executable, distinguishable output from each changed constant.
for (const [offset, opcode, old, changed, input, output] of [
  [108, 0x42, 48, 49, 0n, "1"],
  [1376, 0x41, 45, 43, min, "+9223372036854775808"],
]) {
  const alternate = Buffer.from(raw);
  assert.equal(alternate[start + offset], opcode);
  assert.equal(alternate[start + offset + 1], old);
  alternate[start + offset + 1] = changed;
  assert.notEqual(output, input.toString(10));
  writer(alternate)(input, 17, Buffer.from(output, "ascii"));
}
console.log("Observed changed zero digit and signed-minimum sign");
