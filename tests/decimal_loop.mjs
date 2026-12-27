import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { checkCapacity, decimalWriter } from "./decimal_writer.mjs";

const raw = readFileSync(process.argv[2]);
const index = Number(process.argv[3]);
const start = Number(process.argv[4]);

function writer(bytes) {
  return decimalWriter(bytes, index, 40);
}

const check = writer(raw);
const values = new Set([0n, 1n, 9n, 42n, 98n, 123n, (1n << 64n) - 1n]);
for (let i = 1n; i <= 19n; ++i) {
  for (const delta of [-1n, 0n, 1n]) values.add(10n ** i + delta);
}
for (const delta of [-1n, 0n, 1n]) values.add((1n << 63n) + delta);
checkCapacity("cc_u64", values, (x, prefix, digits, room) => {
  check(x, prefix, digits, x < 10n ? [] : digits, room);
});

// Require each alternate to be executable and observably different. The
// witness 123 needs at most six scratch bytes even with the changed step.
const witnesses = {
  entry: [10n, ":", ""],
  exit: [9n, "99", "9"],
  start: [123n, "123\0"],
  test: [123n, "23"],
  position: [123n, "1\x002\x003\x00"],
  remainder: [123n, "136"],
  quotient: [123n, "113"],
};
const changes = JSON.parse(process.argv[5]);
assert.deepEqual(Object.keys(changes).sort(), Object.keys(witnesses).sort());
for (const [goal, [offset, value]] of Object.entries(changes)) {
  const bytes = Buffer.from(raw);
  bytes[start + offset] = value;
  const [x, result, scratch = result] = witnesses[goal];
  assert.notEqual(result, x.toString(10));
  writer(bytes)(x, 17, Buffer.from(result), Buffer.from(scratch));
}
console.log("cc_u64 observed distinct, non-trapping outputs for all changed fragments");
