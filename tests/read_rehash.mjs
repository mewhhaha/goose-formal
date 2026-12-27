// The compiler stores the next link in the row itself. Check all 17 bytes
// of every LifeRead, including the answer byte outside the projection.
import assert from "node:assert/strict";

export function readRehash(call, memory) {
  const base = memory.grow(4) * 65536;
  const bytes = Buffer.from(memory.buffer);
  const record = base + 13, reads = record + 8193, heads = reads + 154003;
  const readPool = heads - 19, headPool = heads + 35003;
  const header = (offset, data, length, pool, width) => {
    const p = record + offset;
    bytes.fill(0, p, p + 24);
    bytes.writeUInt32LE(data, p);
    bytes.writeUInt32LE(length, p + 4);
    bytes.writeUInt32LE(pool, p + 8);
    bytes.fill(0, pool, pool + 16);
    bytes.writeUInt32LE(data + length * width, pool);
    bytes.writeUInt32LE(data, pool + 8);
  };
  let collisions = 0, runs = 0;
  for (const n of [0, 1, 2, 17, 1024, 2047, 2048, 2049, 4095, 4096, 4097, 8192]) {
    const count = 2 ** Math.floor(Math.log2(Math.max(n, 1024)));
    for (const old of [0, 7, count + 1]) {
      bytes.fill(0xa7, base);
      header(432, reads, n, readPool, 17);
      header(880, heads, old, headPool, 4);
      const slots = [];
      for (let i = 0; i < n; ++i) {
        const pos = reads + 17 * i;
        // Repeat triples to force collisions. Include both signed extremes.
        const j = i % 127, node = j - 2147483648, last = 2147483647 - j, symbol = j - 53;
        bytes.writeInt32LE(node, pos);
        bytes.writeInt32LE(last, pos + 4);
        bytes.writeInt32LE(symbol, pos + 8);
        bytes.writeInt32LE(-37, pos + 12);
        bytes[pos + 16] = i & 1;
        const hash = BigInt.asUintN(64, BigInt(node) * 11400714819323198485n ^
          BigInt(symbol) * 14029467366897019727n ^ BigInt(last) * 1099511628211n);
        slots.push(Number((hash ^ hash >> 29n) % BigInt(count)));
      }
      const expected = Buffer.from(bytes);
      expected.writeUInt32LE(count, record + 884);
      expected.writeUInt32LE(heads + 4 * count, headPool);
      expected.fill(255, heads, heads + 4 * count);
      for (let i = 0; i < n; ++i) {
        const slot = heads + 4 * slots[i], previous = expected.readInt32LE(slot);
        if (previous !== -1) collisions++;
        expected.writeInt32LE(previous, reads + 17 * i + 12);
        expected.writeInt32LE(i, slot);
      }
      assert.equal(call(record), undefined);
      assert.equal(Buffer.compare(bytes, expected), 0, `rehash ${n} reads over ${old} heads`);
      runs++;
    }
  }
  assert(collisions > 0);
  console.log("life_reads_rehash matched", runs, "rebuilds with", collisions, "collisions");
}
