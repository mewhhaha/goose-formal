import assert from "node:assert/strict";

// Read the same input through a DataView and compare the whole memory, so
// a lost, early or misplaced cursor update cannot pass. The cursor and the
// input have no alignment.
export function byteCursor(name, call, memory) {
  const width = {u8: 1, u32: 4, i32: 4, u64: 8}[name.slice(10)];
  const top = 1n << 63n;
  const data = 1031;
  const cell = 613;
  const body = Buffer.from(memory.buffer, 0, 2048);
  const view = new DataView(memory.buffer, 0, 2048);
  const decode = {
    cache_get_u8: at => BigInt(view.getUint8(at)),
    cache_get_u32: at => view.getUint32(at, true),
    cache_get_i32: at => BigInt(view.getInt32(at, true)),
    cache_get_u64: at => view.getBigUint64(at, true),
  }[name];
  const zero = name === "cache_get_u32" ? 0 : 0n;
  const bits = x => typeof x === "number" ? x >>> 0 : BigInt.asUintN(64, x);
  const patterns = [i => 17 * i + 3, i => 255 - 31 * i, () => 0xff, () => 0, i => i % 4 === 3 ? 0x80 : 1,
                    i => i % 4 === 3 ? 0x7f : 0xff];
  let reads = 0, misses = 0, partial = 0;
  for (const pattern of patterns) for (let size = 0; size <= 2 * width + 3; size++) {
    const packed = BigInt.asIntN(64, BigInt(size) << 32n | BigInt(data));
    const far = [1n << 32n, (1n << 32n) + 1n, top - BigInt(width) - 1n];
    for (const pos of [...Array(size + 3).keys()].map(BigInt).concat(far)) {
      body.fill(0xa5);
      for (let i = 0; i < size; i++) body[data + i] = pattern(i);
      view.setBigInt64(cell, pos, true);
      const expected = Buffer.from(body);
      const rest = BigInt(size) - pos;
      const ok = rest >= BigInt(width);
      // The eight-byte reader keeps the low half it has already consumed.
      const taken = ok ? width : width === 8 && rest >= 4n ? 4 : 0;
      expected.writeBigInt64LE(pos + BigInt(taken), cell);
      const value = ok ? decode(data + Number(pos)) : zero;
      const [actual, flag] = call(packed, cell);
      assert.equal(bits(actual), bits(value), `${name} value at ${pos} of ${size}`);
      assert.equal(flag, Number(ok));
      assert.deepEqual(body, expected);
      ok ? reads++ : taken ? partial++ : misses++;
    }
  }
  // The entry condition excludes negative positions. The bounds check still aborts.
  body.fill(0);
  view.setBigInt64(cell, -1n, true);
  assert.throws(() => call(BigInt.asIntN(64, 16n << 32n | BigInt(data)), cell), /unexpected import call abort/);
  assert.equal(view.getBigInt64(cell, true), -1n);
  console.log(`${name} passed ${reads} reads, ${partial} half reads and ${misses} misses with exact cursors.`);
}

// Compare every short literal at every position with a slice of the input,
// again over the whole memory.
export function cursorMatch(name, call, memory) {
  const top = 1n << 63n;
  const text = 1031, literal = 1543, cell = 613;
  const body = Buffer.from(memory.buffer, 0, 2048);
  const view = new DataView(memory.buffer, 0, 2048);
  const pack = (at, size) => BigInt.asIntN(64, BigInt(size) << 32n | BigInt(at));
  const texts = [[], [0], [97, 98, 97, 98, 97], [255, 0, 128, 255, 0, 128], [97, 97, 97, 97]].map(Buffer.from);
  const literals = [[], [0], [97], [97, 98], [98, 97, 98], [128, 255], [97, 97, 98], [0, 128, 255, 0, 129],
                    [97, 98, 97, 98, 97, 98]].map(Buffer.from);
  let hits = 0, misses = 0, past = 0;
  for (const xs of texts) for (const ys of literals) {
    const far = [1n << 32n, (1n << 32n) + 1n, top - BigInt(ys.length) - 1n];
    for (const pos of [...Array(xs.length + 3).keys()].map(BigInt).concat(far)) {
      body.fill(0xa5);
      xs.copy(body, text);
      ys.copy(body, literal);
      view.setBigInt64(cell, pos, true);
      const expected = Buffer.from(body);
      const end = pos + BigInt(ys.length);
      const fits = end <= BigInt(xs.length);
      const ok = fits && xs.subarray(Number(pos), Number(end)).equals(ys);
      if (ok) expected.writeBigInt64LE(end, cell);
      assert.equal(call(pack(text, xs.length), cell, pack(literal, ys.length)), Number(ok),
                   `${name} at ${pos} of ${xs.length} with ${ys.length}`);
      assert.deepEqual(body, expected);
      ok ? hits++ : fits ? misses++ : past++;
    }
  }
  assert(hits > 0 && misses > 0 && past > 0);
  // The entry condition excludes negative positions. The slice check still aborts.
  body.fill(0);
  view.setBigInt64(cell, -2n, true);
  assert.throws(() => call(pack(text, 4), cell, pack(literal, 1)), /unexpected import call abort/);
  assert.equal(view.getBigInt64(cell, true), -2n);
  console.log(`${name} passed ${hits} matches, ${misses} mismatches and ${past} short inputs with exact cursors.`);
}

// A bounded length moves the cursor whenever four bytes are left, also
// when its value is outside the bounds.
export function boundedLength(name, call, memory) {
  const top = 1n << 63n;
  const data = 1031, cell = 613;
  const body = Buffer.from(memory.buffer, 0, 2048);
  const pack = size => BigInt.asIntN(64, BigInt(size) << 32n | BigInt(data));
  const values = [0, 1, 7, 255, 256, 0x7fffffff, 0x80000000, 0xffffffff];
  const bounds = [-top, -1n, 0n, 1n, 7n, 256n, 0x7fffffffn, 0x80000000n, 0xffffffffn, 1n << 32n, top - 1n];
  let inside = 0, outside = 0, short = 0;
  for (const value of values) for (const size of [0, 3, 4, 7, 11]) {
    for (const pos of [0, 1, 3, 4, 7, 8, 12].map(BigInt).concat(1n << 32n, top - 5n)) {
      const ok = pos + 4n <= BigInt(size);
      for (const low of bounds) for (const high of bounds) {
        body.fill(0xa5);
        if (ok) body.writeUInt32LE(value, data + Number(pos));
        body.writeBigInt64LE(pos, cell);
        const expected = Buffer.from(body);
        if (ok) expected.writeBigInt64LE(pos + 4n, cell);
        const length = ok ? BigInt(value) : 0n;
        const accepted = ok && low <= length && length <= high;
        assert.deepEqual(call(pack(size), cell, low, high), [length, Number(accepted)],
                         `${name} ${value} at ${pos} of ${size} in ${low}..${high}`);
        assert(body.equals(expected));
        accepted ? inside++ : ok ? outside++ : short++;
      }
    }
  }
  assert(inside > 0 && outside > 0 && short > 0);
  // The entry condition excludes negative positions. The bounds check still aborts.
  body.fill(0);
  body.writeBigInt64LE(-1n, cell);
  assert.throws(() => call(pack(16), cell, 0n, 9n), /unexpected import call abort/);
  assert.equal(body.readBigInt64LE(cell), -1n);
  console.log(`${name} passed ${inside} lengths in bounds, ${outside} outside and ${short} short inputs.`);
}
