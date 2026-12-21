import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

// Supply the i32 result of the inlined helper to local 19. The original
// br_if skips the sentinel arm. Return 1 on that arm and 0 on the skip.
function branch(guard) {
  const code = [1,19,0x7f, 0x20,0, 0x21,19, 0x02,0x40, ...guard,
                0x41,1,0x0f, 0x0b, 0x41,0,0x0b];
  const mod = new WebAssembly.Module(Uint8Array.from([
    0,97,115,109,1,0,0,0, 1,6,1,0x60,1,0x7f,1,0x7f,
    3,2,1,0, 7,5,1,1,120,0,0, 10,code.length+2,1,code.length,...code
  ]));
  return new WebAssembly.Instance(mod).exports.x;
}

const raw = readFileSync(0);
assert(WebAssembly.validate(raw));
const at = Number(process.argv[2]);
const guard = raw.subarray(at, at + 9);
const stock = branch(guard);
const changed = Buffer.from(guard);
changed[3] = 0x7c; // i64.const -4
const other = branch(changed);
const sameLowBits = branch([...guard.subarray(0,3), 0xfd,0xff,0xff,0xff,0x0f,
                            ...guard.subarray(4)]); // i64.const 4294967293

// The real guard wraps the literal to i32. An i64 equality is a separate
// control where changing the widening instruction is observable.
const wide = op => branch([...guard.subarray(0,2), op, ...guard.subarray(2,4),
                            0x51, ...guard.subarray(6)]);
const signed = wide(0xac), unsigned = wide(0xad);
const cases = [-2147483648, -4, -3, -2, -1, 0, 1, 3, 2147483647, 0xfffffffd];
for (const x of cases) {
  const hit = Number((x | 0) === -3);
  assert.equal(stock(x), hit);
  assert.equal(sameLowBits(x), hit);
  assert.equal(other(x), Number((x | 0) === -4));
  assert.equal(signed(x), hit);
  assert.equal(unsigned(x), 0);
}
assert.notEqual(stock(-3), other(-3));
assert.notEqual(signed(-3), unsigned(-3));
console.log("Node checked", cases.length, "guard inputs, changed literal and separate i64 widening controls");
