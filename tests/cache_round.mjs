import assert from "node:assert/strict";

// Rotate a fixed-width sequence of digits, independent of the two Wasm
// shifts and the compiler's truncation of the shift count.
function rotate(x, count) {
  const bits = x.toString(2).padStart(64, "0");
  return BigInt("0b" + bits.slice(count) + bits.slice(0, count));
}

function round(a, b, c, d) {
  const ab = BigInt.asUintN(64, a + b);
  const cd = BigInt.asUintN(64, c + d);
  const y = rotate(b, 13) ^ ab;
  const w = rotate(d, 16) ^ cd;
  const x = BigInt.asUintN(64, rotate(ab, 32) + w);
  const z = BigInt.asUintN(64, cd + y);
  return [x, rotate(y, 17) ^ z, rotate(z, 32), rotate(w, 21) ^ x];
}

export function cacheRound(name, call, memory, signature) {
  const top = 1n << 63n;
  const max = 2n * top - 1n;
  const words = [0n, 1n, top - 1n, top, max - 1n, max, 0x829e5174f0a3bc6dn];
  const body = Buffer.from(memory.buffer, 0, 512);
  const address = 123;
  assert.equal(signature.projected.bytes, 40);
  assert.deepEqual(signature.projected.observed.map(f => f.offset), [0, 8, 16, 24]);
  let cases = 0;
  for (const [i, a] of words.entries()) for (const [j, b] of words.entries()) {
    const c = words[(i + 2 * j) % words.length];
    const d = words[(2 * i + j) % words.length];
    for (const count of words) {
      body.fill(0xa5);
      [a, b, c, d, count].forEach((v, k) => body.writeBigUInt64LE(v, address + 8 * k));
      const expected = Buffer.from(body);
      round(a, b, c, d).forEach((v, k) => expected.writeBigUInt64LE(v, address + 8 * k));
      assert.equal(call(address), undefined);
      assert.deepEqual(body, expected);
      ++cases;
    }
  }
  console.log(`${name} passed ${cases} state updates including the record frame.`);
}
