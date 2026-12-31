// The old table is copied into a fresh channel before the receiver's
// table is cleared. Check every byte outside the channel and frame.
import assert from "node:assert/strict";

export function listRehash(call, {memory, a, s, n, e}, wasm) {
  assert(wasm.empty_channels && wasm.scratch_bytes === 56);
  const channel = n.value, frame = s.value;
  const edge = i => new DataView(memory.buffer).getUint32(e.value + 4 * i, true);
  const low = edge(channel), high = edge(channel + 1);
  assert(frame + 56 <= low && high - low > 16 * 1025);
  memory.grow(Math.max(0, Math.ceil(high / 65536) - memory.buffer.byteLength / 65536));
  const base = memory.grow(2) * 65536;
  const bytes = Buffer.from(memory.buffer);
  const record = base + 13, header = record + 1264, rows = record + 8193, pool = rows + 85003;
  let runs = 0, collisions = 0;
  for (const old of [0, 1, 2, 31, 510, 511, 512, 1022, 1023, 1024, 1025]) {
    const cases = Array.from(new Set([0, old >> 1, old]), count => [count, count]);
    // The guard allows a stale count when every live row still fits.
    // These runs fill the final slot, with and without a vacant input.
    if (old >= 1024) cases.push([0, 1024]);
    for (const [count, live] of cases) {
      bytes.fill(0xa7, base);
      bytes.fill(0, header, header + 24);
      bytes.writeUInt32LE(rows, header);
      bytes.writeUInt32LE(old, header + 4);
      bytes.writeUInt32LE(pool, header + 8);
      bytes.writeBigInt64LE(BigInt(count), header + 24);
      bytes.fill(0, pool, pool + 16);
      bytes.writeUInt32LE(rows + old * 16, pool);
      bytes.writeUInt32LE(rows, pool + 8);
      // A run of colliding keys wraps around the end of the new table.
      for (let i = 0; i < old; ++i) {
        const p = rows + i * 16;
        const key = i === 1 ? -(1n << 63n) : BigInt(i * 8192 - (i % 7) - 1);
        bytes.writeBigInt64LE(key, p);
        bytes.writeInt32LE(i >= old - live ? i : -2147483648, p + 8);
        bytes.writeInt32LE(2147483647 - i, p + 12);
      }
      const snapshot = Buffer.from(bytes.subarray(rows, rows + 16 * old));
      const expected = Buffer.from(bytes);
      const size = 2 ** Math.max(10, Math.floor(Math.log2(2 * (count + 1))) + 1);
      expected.writeUInt32LE(size, header + 4);
      expected.writeUInt32LE(rows + 16 * size, pool);
      for (let p = rows; p < rows + 16 * size; p += 16) {
        expected.fill(255, p, p + 12);
        expected.fill(0, p + 12, p + 16);
      }
      for (let i = 0; i < old; ++i) {
        const p = rows + 16 * i;
        if (bytes.readInt32LE(p + 8) < 0) continue;
        let slot = Number(bytes.readBigInt64LE(p) & BigInt(size - 1));
        while (expected.readInt32LE(rows + slot * 16 + 8) >= 0) {
          slot = (slot + 1) % size;
          collisions++;
        }
        bytes.copy(expected, rows + slot * 16, p, p + 16);
      }
      assert.equal(call(record), undefined);
      assert.equal(memory.buffer, bytes.buffer);
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      // The released channel still holds the pre-clear image.
      assert.equal(bytes.readUInt32LE(frame), low);
      assert.equal(bytes.readUInt32LE(frame + 4), old);
      assert.equal(bytes.readUInt32LE(high - 16), low + snapshot.length);
      assert(bytes.subarray(low, low + snapshot.length).equals(snapshot));
      for (const [start, end] of [[0, frame], [frame + 56, low], [high, bytes.length]]) {
        assert(bytes.subarray(start, end).equals(expected.subarray(start, end)), `rehash ${live} live, count ${count} / ${old}`);
      }
      runs++;
    }
  }
  assert(collisions > 0);
  console.log("life_list_rehash matched", runs, "rebuilds with", collisions, "collisions");
}
