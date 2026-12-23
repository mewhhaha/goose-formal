import assert from "node:assert/strict";

// Hand the bits over inside Wasm. A number that passes through JavaScript
// could lose the payload of a NaN.
function fromBits(fn) {
  const section = (id, bytes) => [id, bytes.length, ...bytes];
  const body = [0, 0x20, 0, 0xbf, 0x10, 0, 0x0b];
  const adapter = new WebAssembly.Module(Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [2, 0x60, 1, 0x7c, 1, 0x7e, 0x60, 1, 0x7e, 1, 0x7e]),
    ...section(2, [1, 1, 109, 1, 102, 0, 0]),
    ...section(3, [1, 1]),
    ...section(7, [1, 1, 120, 0, 1]),
    ...section(10, [1, body.length, ...body]),
  ));
  return new WebAssembly.Instance(adapter, {m: {f: fn}}).exports.x;
}

export function floatBits(call, stack, memory) {
  const run = fromBits(call);
  const sign = 1n << 63n, top = 1n << 52n;
  const words = new Set();
  for (const exponent of [0n, 1n, 1022n, 1023n, 1024n, 2046n, 2047n]) {
    for (const fraction of [0n, 1n, 255n, 256n, 0x8040201008040n, top / 2n - 1n, top / 2n, top - 1n]) {
      words.add(exponent * top + fraction).add(sign + exponent * top + fraction);
    }
  }
  // One byte at a time shows its position. The others stay zero or full.
  for (let k = 0n; k < 8n; k++) {
    for (const byte of [1n, 127n, 128n, 255n]) {
      words.add(byte << 8n * k).add((1n << 64n) - 1n ^ byte << 8n * k);
    }
  }
  let seed = 0x9e3779b97f4a7c15n;
  for (let i = 0; i < 1000; i++) {
    seed = BigInt.asUintN(64, 6364136223846793005n * seed + 1442695040888963407n);
    words.add(seed);
  }
  const start = stack.value;
  let nans = 0;
  // The function writes only above the stack pointer and puts it back.
  const below = Buffer.from(memory.buffer.slice(0, start));
  for (const bits of words) {
    assert.equal(BigInt.asUintN(64, run(bits)), bits, bits.toString(16));
    assert.equal(stack.value, start);
    if ((bits & ~sign) > 2047n * top) nans++;
  }
  assert(below.equals(Buffer.from(memory.buffer.slice(0, start))));
  for (const [value, bits] of [[0, 0n], [1, 1023n * top], [-2, -sign + 1024n * top], [Infinity, 2047n * top]]) {
    assert.equal(call(value), BigInt.asIntN(64, bits));
  }
  console.log("float_bits kept", words.size, "bit patterns,", nans, "of them NaNs");
}
