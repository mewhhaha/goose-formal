// Run the optimized two-level read with unaligned tables, repeated
// addresses, shared payloads and slices ending exactly at the page end.
import assert from "node:assert/strict";
import { checkTextSlices } from "../tools/receiver.mjs";

export function daemonSock(call, memory, receipt) {
  const base = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, base, 65536);
  const packed = (offset, n) => BigInt(base + offset) | (BigInt(n) << 32n);
  const verify = (slice, record) => checkTextSlices(receipt, memory, slice, base + record);
  const write = (at, data, n) => bytes.writeBigUInt64LE(packed(data, n), at);

  bytes.fill(0);
  assert.throws(() => verify(packed(65529, 1), 0), /slice table outside memory/);
  assert.throws(() => verify(packed(65536, 0), 65536 - 217), /record outside memory/);
  assert.throws(() => verify(1n << 64n, 0), /packed i64/);
  assert.throws(() => verify(-1n, 0), /slice table outside memory/);
  write(8, 65536, 1);
  assert.throws(() => verify(packed(0, 2), 32), /payload 1 outside memory/);
  write(8, 65537, 0);
  assert.throws(() => verify(packed(0, 2), 32), /payload 1 outside memory/);

  let absent = 0, whole = 0, trimmed = 0, traps = 0;
  for (const n of [0, 1, 2, 5, 37]) {
    const count = BigInt(n);
    const indices = new Set([-(1n << 63n), -1n, 0n, 1n, count / 2n, count - 1n, count, count + 1n,
                             1n << 32n, (1n << 63n) - 1n]);
    for (const [table, opt] of [[11, 11 + 8 * n], [65536 - 8 * n, 3], [405, 65536 - 218]]) {
      const slice = packed(table, n);
      for (const length of [0, 1, 13, 14, 15, 127, 256]) {
        for (let i = 0; i < bytes.length; i++) bytes[i] = (13 * i + n) & 255;
        const rows = [];
        for (let i = 0; i < n; i++) {
          const size = i % 2 ? length + 1 : length;
          const data = Math.min(65536 - size, [1023, 1024, 1023, 65536 - size, opt, table][i % 6]);
          write(table + 8 * i, data, size);
          rows.push({data, size});
        }
        for (const index of indices) for (const strip of [0, 1, 255]) {
          bytes.writeBigInt64LE(index, opt + 209);
          bytes[opt + 217] = strip;
          const before = Buffer.from(bytes);
          assert.deepEqual(verify(slice, opt), {data: base + table, length: n});
          const run = () => BigInt.asUintN(64, call(slice, base + opt));
          if (index < 0n) {
            assert.equal(run() >> 32n, 0n);
            absent++;
          } else if (index >= count || (strip && rows[Number(index)].size < 14)) {
            assert.throws(run, {message: "unexpected import call abort"});
            traps++;
          } else {
            const {data, size} = rows[Number(index)];
            const skip = strip ? 14 : 0;
            assert.equal(run(), packed(data + skip, size - skip));
            if (strip) trimmed++;
            else whole++;
          }
          assert.ok(bytes.equals(before), "a read-only call changed the input page");
        }
      }
    }
  }
  assert.ok(absent && whole && trimmed && traps);
  console.log("driver_daemon_sock matched", {absent, whole, trimmed, traps});
}
