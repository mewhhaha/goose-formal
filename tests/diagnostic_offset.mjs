// Run only the address expression with a supplied base. No memory access.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const part = readFileSync(0);
assert.equal(part.toString("hex"), "20154188046a");

function expression(ops) {
  // Give local 21 the incoming address.
  const body = [1, 21, 0x7f, 0x20, 0, 0x21, 21, ...ops, 0x0b];
  const code = Uint8Array.from([
    0,97,115,109,1,0,0,0, 1,6,1,0x60,1,0x7f,1,0x7f,
    3,2,1,0, 7,5,1,1,120,0,0, 10,body.length+2,1,body.length,...body
  ]);
  const {x} = new WebAssembly.Instance(new WebAssembly.Module(code)).exports;
  return base => x(base) >>> 0;
}

const width = 65 * 8, size = 3120;
function check(base, result) {
  assert(base + size < 2 ** 32, "frame wraps");
  assert(result >= base && result + width <= base + size, "row exceeds frame");
  assert.equal(result - base, width, "wrong row");
}

const add = expression(part);
for (const base of [0, 1024, 2 ** 32 - 65536 - size]) check(base, add(base));

// 512 points at cell 64 of row zero. 2608 leaves only 512 bytes.
for (const [offset, reason] of [[512, "wrong row"], [2608, "row exceeds frame"]]) {
  const other = expression([0x20, 21, 0x41, 128 | (offset & 127), offset >> 7, 0x6a]);
  const result = other(1024);
  assert.equal(result, 1024 + offset);
  assert.throws(() => check(1024, result), e => e.code === "ERR_ASSERTION" && e.message.startsWith(reason));
}

// Standard i32 arithmetic wraps to zero here. The incoming frame cannot fit.
const wrapping = 2 ** 32 - width;
assert.equal(add(wrapping), 0);
assert.throws(() => check(wrapping, add(wrapping)), /frame wraps/);
console.log("Node checked the address expression, prior row, overrun and unsigned carry");
