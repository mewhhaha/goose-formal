// The old table is copied into a fresh channel before the receiver's
// table is cleared. Check every byte outside the channel and frame.
import assert from "node:assert/strict";

export const listRebuilds = new Map([
  ["life_list_rehash", {minimum: 1024, offset: 1264}],
  ["life_summary_reserve", {minimum: 2048, offset: 844}],
  ["life_span_rehash", {minimum: 256, offset: 3520}],
  ["life_typed_rehash", {minimum: 128, offset: 3264}],
]);

function pairKey(bytes, p) {
  const x = BigInt(bytes.readInt32LE(p)), y = BigInt(bytes.readInt32LE(p + 4));
  const h = BigInt.asUintN(64, (x * 11400714819323198485n) ^ (y * 14029467366897019727n));
  return h ^ (h >> 29n);
}

export function listRehash(name, call, {memory, a, s, n, e}, wasm) {
  const summary = name === "life_summary_reserve";
  const span = name === "life_span_rehash", mixed = span || name === "life_typed_rehash";
  const {minimum, offset} = listRebuilds.get(name);
  const marker = span ? 0 : 8, stride = mixed ? 12 : 16, scratch = mixed ? 48 : 56;
  assert(wasm.empty_channels && wasm.scratch_bytes === scratch);
  const channel = n.value, frame = s.value;
  const edge = i => new DataView(memory.buffer).getUint32(e.value + 4 * i, true);
  const low = edge(channel), high = edge(channel + 1);
  assert(frame + scratch <= low && high - low > stride * 1025);
  memory.grow(Math.max(0, Math.ceil(high / 65536) - memory.buffer.byteLength / 65536));
  const base = memory.grow(2) * 65536;
  const bytes = Buffer.from(memory.buffer);
  const record = base + 13, header = record + offset;
  const countAt = header + (summary ? 28 : 24), rows = record + 8193, pool = rows + 85003;
  let runs = 0, spared = 0, collisions = 0;
  const lengths = [0, 1, 2, 31, 510, 511, 512, 1022, 1023, 1024, 1025];
  if (mixed) lengths.push(minimum / 2 - 1, minimum / 2, minimum - 1, minimum, minimum + 1);
  for (const old of lengths) {
    const cases = Array.from(new Set([0, old >> 1, old]), count => [count, count]);
    // The guard allows a stale count when every live row still fits.
    // These runs fill the final slot, with and without a vacant input.
    if (!summary && old >= minimum) cases.push([0, minimum]);
    // At 2 * (count + 1) the summary table grows. One row more
    // must return without copying, clearing or reinserting any slot.
    if (summary && old >= 1024) cases.push([511, 1024]);
    for (const [count, live] of cases) {
      bytes.fill(0xa7, base);
      bytes.fill(0, header, header + 24);
      bytes.writeUInt32LE(rows, header);
      bytes.writeUInt32LE(old, header + 4);
      bytes.writeUInt32LE(pool, header + 8);
      bytes.writeBigInt64LE(BigInt(count), countAt);
      bytes.fill(0, pool, pool + 16);
      bytes.writeUInt32LE(rows + old * stride, pool);
      bytes.writeUInt32LE(rows, pool + 8);
      // A run of colliding keys wraps around the end of the new table.
      for (let i = 0; i < old; ++i) {
        const p = rows + i * stride;
        const occupied = i >= old - live;
        if (mixed) {
          // Repeated keys and both signed extrema exercise the extension,
          // the wrapping products and the vacancy marker separately.
          const first = i === 1 && !span ? -2147483648 : i % 11;
          bytes.writeInt32LE(span && !occupied ? -2147483648 : first, p);
          bytes.writeInt32LE(i === 2 ? 2147483647 : i % 3 - 2147483648, p + 4);
          bytes.writeInt32LE(span || occupied ? i : -2147483648, p + 8);
        } else {
          const key = i === 1 ? -(1n << 63n) : BigInt(i * 8192 - (i % 7) - 1);
          bytes.writeBigInt64LE(key, p);
          bytes.writeInt32LE(occupied ? i : -2147483648, p + 8);
          bytes.writeInt32LE(2147483647 - i, p + 12);
        }
      }
      const snapshot = Buffer.from(bytes.subarray(rows, rows + stride * old));
      const expected = Buffer.from(bytes);
      if (summary && old > 2 * (count + 1)) {
        assert.equal(call(record), undefined);
        assert.equal(memory.buffer, bytes.buffer);
        assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
        assert(bytes.subarray(0, frame).equals(expected.subarray(0, frame)));
        assert(bytes.subarray(frame + scratch).equals(expected.subarray(frame + scratch)));
        spared++;
        continue;
      }
      let size = minimum;
      while (size <= 2 * (count + 1)) size *= 2;
      assert(rows + stride * size <= pool);
      expected.writeUInt32LE(size, header + 4);
      expected.writeUInt32LE(rows + stride * size, pool);
      for (let p = rows; p < rows + stride * size; p += stride) {
        expected.fill(255, p, p + 12);
        if (!mixed) expected.fill(summary ? 255 : 0, p + 12, p + stride);
      }
      for (let i = 0; i < old; ++i) {
        const p = rows + stride * i;
        if (bytes.readInt32LE(p + marker) < 0) continue;
        const key = mixed ? pairKey(bytes, p) : bytes.readBigInt64LE(p);
        let slot = Number(key & BigInt(size - 1));
        while (expected.readInt32LE(rows + slot * stride + marker) >= 0) {
          slot = (slot + 1) % size;
          collisions++;
        }
        bytes.copy(expected, rows + slot * stride, p, p + stride);
      }
      assert.equal(call(record), undefined);
      assert.equal(memory.buffer, bytes.buffer);
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      // The released channel still holds the pre-clear image.
      assert.equal(bytes.readUInt32LE(frame), low);
      assert.equal(bytes.readUInt32LE(frame + 4), old);
      assert.equal(bytes.readUInt32LE(high - 16), low + snapshot.length);
      assert(bytes.subarray(low, low + snapshot.length).equals(snapshot));
      for (const [start, end] of [[0, frame], [frame + scratch, low], [high, bytes.length]]) {
        assert(bytes.subarray(start, end).equals(expected.subarray(start, end)), `rehash ${live} live, count ${count} / ${old}`);
      }
      runs++;
    }
  }
  assert(collisions > 0);
  if (summary) assert(spared > 0);
  console.log(name, "matched", runs, "rebuilds,", collisions, "collisions and", spared, "early returns");
}
