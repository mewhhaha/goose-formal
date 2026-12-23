import assert from "node:assert/strict";

// Hand the bits over inside Wasm. A number that passes through JavaScript
// could lose the payload of a NaN.
function fromBits(fn, record) {
  const section = (id, bytes) => [id, bytes.length, ...bytes];
  const at = record ? [0x7f] : [], result = record ? [0] : [1, 0x7e];
  const body = record ? [0, 0x20, 0, 0x20, 1, 0xbf, 0x10, 0, 0x0b] : [0, 0x20, 0, 0xbf, 0x10, 0, 0x0b];
  const type = word => [0x60, at.length + 1, ...at, word, ...result];
  const adapter = new WebAssembly.Module(Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [2, ...type(0x7c), ...type(0x7e)]),
    ...section(2, [1, 1, 109, 1, 102, 0, 0]),
    ...section(3, [1, 1]),
    ...section(7, [1, 1, 120, 0, 1]),
    ...section(10, [1, body.length, ...body]),
  ));
  return new WebAssembly.Instance(adapter, {m: {f: fn}}).exports.x;
}

function patterns() {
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
  return words;
}

const isNaN64 = bits => (bits & (1n << 63n) - 1n) > 2047n << 52n;

export function floatBits(call, stack, memory) {
  const run = fromBits(call), words = patterns(), top = 1n << 52n;
  const start = stack.value;
  let nans = 0;
  // The function writes only above the stack pointer and puts it back.
  const below = Buffer.from(memory.buffer.slice(0, start));
  for (const bits of words) {
    assert.equal(BigInt.asUintN(64, run(bits)), bits, bits.toString(16));
    assert.equal(stack.value, start);
    if (isNaN64(bits)) nans++;
  }
  assert(below.equals(Buffer.from(memory.buffer.slice(0, start))));
  for (const [value, bits] of [[0, 0n], [1, 1023n * top], [-2, -(1n << 63n) + 1024n * top], [Infinity, 2047n * top]]) {
    assert.equal(call(value), BigInt.asIntN(64, bits));
  }
  console.log("float_bits kept", words.size, "bit patterns,", nans, "of them NaNs");
}

// A setter writes the eight bytes of its field and nothing else.
export function floatSetter(name, call, stack, memory) {
  const run = fromBits(call, true), start = stack.value;
  const record = start + 4096, bytes = new Uint8Array(memory.buffer, record - 256, 512);
  let count = 0;
  for (const bits of patterns()) {
    const before = bytes.map((_, i) => 37 * i + count);
    bytes.set(before);
    run(record, bits);
    new DataView(before.buffer).setBigUint64(256, bits, true);
    assert.deepEqual(bytes, before, bits.toString(16));
    assert.equal(stack.value, start);
    count++;
  }
  console.log(name, "stored", count, "bit patterns");
}
