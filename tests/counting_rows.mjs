// The caller supplies one unaligned, disjoint destination for a whole
// row. Following the link has to stop at the requested position.
import assert from "node:assert/strict";

export function countingRow(name, call, {memory, a}, wasm) {
  assert(wasm.empty_channels && wasm.result_abi === "indirect");
  const [offset, width] = name === "check_binding_at" ? [1104, 25] : [1344, 41];
  const base = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer);
  const c = base + 13, list = c + 4098, rows = list + 35, dest = rows + 39001;
  let runs = 0;
  for (const n of [1, 2, 7, 32, 512]) {
    const row = i => rows + i * width;
    for (const cycle of [false, true]) {
      bytes.fill(0xa7, base);
      bytes.fill(0, c + offset, c + offset + 24);
      bytes.writeUInt32LE(rows, c + offset);
      bytes.writeUInt32LE(n, c + offset + 4);
      // A backward walk with a step of three visits every row for
      // lengths coprime to three. A cyclic walk may revisit a row.
      const order = Array.from({length: n}, (_, i) => n - 1 - (i * 3) % n);
      bytes.writeBigInt64LE(BigInt(order[0]), list);
      bytes.writeBigInt64LE(BigInt(order.at(-1)), list + 8);
      bytes.writeBigInt64LE(BigInt(n), list + 16);
      for (let i = 0; i < n; ++i) {
        const p = row(order[i]);
        bytes.writeBigInt64LE(-(1n << 63n) + BigInt(i), p);
        bytes.writeBigInt64LE((1n << 63n) - BigInt(i + 1), p + 8);
        bytes.writeBigInt64LE(BigInt(order[i + 1] ?? (cycle ? order[0] : -1)), p + 16);
        if (width === 41) {
          bytes.writeBigInt64LE(BigInt(i * 101), p + 24);
          bytes.writeBigInt64LE(BigInt(-i - 153), p + 32);
        }
        bytes[p + width - 1] = (i + n) & 1;
      }
      const expected = Buffer.from(bytes);
      const positions = [-(1n << 63n), -1n, 0n, BigInt(n >> 1), BigInt(n - 1)];
      if (cycle) positions.push(BigInt(n));
      for (const index of new Set(positions)) {
        const p = row(order[index < 0n ? 0 : Number(index) % n]);
        expected.copy(expected, dest, p, p + width);
        bytes.fill(0x5c, dest, dest + width);
        assert.equal(call(c, list, index, dest), dest);
        assert.equal(a.value, 0);
        assert.equal(memory.buffer, bytes.buffer);
        assert(bytes.equals(expected), `${name} copied the wrong bytes at ${n}/${index}`);
        runs++;
      }
    }
  }
  console.log(name, "matched", runs, "whole-row returns");
}
