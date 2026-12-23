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
  const direct = name === "cache_sip_round";
  const byte = name === "cache_sp_u8";
  const values = direct ? [null] : byte ? Array.from({length: 256}, (_, n) => n) : words;
  assert.deepEqual(signature.projected.observed.map(f => f.offset), direct ? [0, 8, 16, 24] : [0, 8, 16, 24, 32]);
  let cases = 0;
  for (const [i, a] of words.entries()) for (const [j, b] of words.entries()) {
    const c = words[(i + 2 * j) % words.length];
    const d = words[(2 * i + j) % words.length];
    for (const count of words) for (const value of values) {
      body.fill(0xa5);
      [a, b, c, d, count].forEach((v, k) => body.writeBigUInt64LE(v, address + 8 * k));
      const expected = Buffer.from(body);
      const input = direct ? 0n : byte ? BigInt(256 + value) : value;
      const fields = round(a, b, c, d ^ input);
      fields[0] ^= input;
      if (!direct) fields.push(BigInt.asUintN(64, count + 1n));
      fields.forEach((v, k) => expected.writeBigUInt64LE(v, address + 8 * k));
      const args = direct ? [] : [byte ? value : BigInt.asIntN(64, value)];
      assert.equal(call(address, ...args), undefined);
      assert.deepEqual(body, expected);
      ++cases;
    }
  }
  console.log(`${name} passed ${cases} state updates including the record frame.`);
}

// The hash is a record inside the worker. Both type tables are borrowed
// slices, so check the whole memory after every call.
export function typeHash(name, call, memory, signature) {
  const {projected} = signature;
  const [worker] = projected.others;
  const [{ordinal, offset, record}] = worker.observed;
  assert.deepEqual([worker.bytes, worker.observed.length, ordinal, record.bytes], [119, 1, 0, 40]);
  assert.deepEqual(record.observed.map(f => f.offset), [0, 8, 16, 24, 32]);
  const [first, second] = projected.observed.map(f => f.offset);
  const mask = 0xffffffffffffffffn;
  const words = [0n, 1n, 1n << 63n, mask, 0x829e5174f0a3bc6dn, 0x7a00000000000000n];
  const body = Buffer.from(memory.buffer);
  const context = 211, owner = 503, left = body.length - 128, right = left - 72;
  const slice = (at, data, length) => {
    body.writeUInt32LE(data, at);
    body.writeUInt32LE(length, at + 4);
  };
  const absorb = ([a, b, c, d, count], value) => {
    const [x, ...rest] = round(a, b, c, d ^ value);
    return [x ^ value, ...rest, BigInt.asUintN(64, count + 1n)];
  };
  let absorbed = 0, markers = 0, faults = 0;
  const saved = Buffer.from(body);
  for (const [n, m] of [[0, 0], [4, 4], [4, 2], [2, 4]]) for (let salt = 0; salt < words.length; ++salt) {
    for (const id of [-(1n << 63n), -1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, (1n << 63n) - 1n]) {
      body.set(saved);
      body.fill(0xa5, context, owner + worker.bytes + 32);
      body.fill(0x5a, right - 8);
      slice(context + first, left, n);
      slice(context + second, right, m);
      const h0 = Array.from({length: n}, (_, i) => words[(i + salt) % words.length]);
      const h1 = Array.from({length: m}, (_, i) => words[(3 * i + salt + 1) % words.length] ^ BigInt(i));
      h0.forEach((v, i) => body.writeBigUInt64LE(v, left + 8 * i));
      h1.forEach((v, i) => body.writeBigUInt64LE(v, right + 8 * i));
      let state = Array.from({length: 5}, (_, i) => words[(i * salt + i) % words.length]);
      state.forEach((v, i) => body.writeBigUInt64LE(v, owner + offset + 8 * i));
      const i = Number(id), known = id >= 0n && id < BigInt(n);
      const invoke = () => call(context, owner, id);
      if (known && i >= m) {
        assert.throws(invoke, /unreachable|unexpected import call/);
        ++faults;
        continue;
      }
      state = known ? absorb(absorb(state, h0[i]), h1[i]) : absorb(state, 0x7an << 56n);
      const expected = Buffer.from(body);
      state.forEach((v, k) => expected.writeBigUInt64LE(v, owner + offset + 8 * k));
      assert.equal(invoke(), undefined);
      assert(body.equals(expected));
      if (known) ++absorbed; else ++markers;
    }
  }
  assert(absorbed && markers && faults);
  console.log(`${name} passed ${absorbed} table hashes, ${markers} markers and ${faults} read faults.`);
}
