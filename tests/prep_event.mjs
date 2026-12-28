// Exercise the optimized caller with the packed i64[:] ABI. Check every
// byte in the page, including the other fields and the unwritten rows.
import assert from "node:assert/strict";
import { checkWritableSlice } from "../tools/receiver.mjs";

export function prepEvent(call, memory, receipt) {
  const base = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, base, 65536);
  const min = -(1n << 63n), max = (1n << 63n) - 1n;
  const words = [min, -1n, 0n, 1n, max, 0x12345678abcdef01n, 0xabcdef0123456789n];
  const verify = (record, slice) => checkWritableSlice(receipt, memory, record, slice);
  const one = (data) => (1n << 32n) | BigInt(base + data);
  // Overlaps with an unobserved byte, the last byte, and a later element.
  for (const slice of [one(0), one(29), (2n << 32n) | BigInt(base - 8)]) {
    assert.throws(() => verify(base, slice), /overlaps record/);
  }
  assert.throws(() => verify(base, one(65529)), /outside memory/);
  assert.throws(() => verify(base, -1n), /outside memory/);
  assert.throws(() => verify(base + 65507, one(0)), /outside memory/);
  assert.throws(() => verify(base, (1n << 64n) | one(41)), /packed i64/);
  assert.deepEqual(verify(base, BigInt(base)), {data: base, length: 0});
  let stores = 0, full = 0, traps = 0;
  for (const n of [0, 1, 2, 17, 256, 4095]) {
    const length = BigInt(n);
    const positions = new Set([min, -1n, 0n, 1n, length / 2n, length - 1n, length, length + 1n, max]);
    for (const [out, data] of [[11, 41], [57 + 8 * n, 57], [131, 65536 - 8 * n]]) {
      const slice = (length << 32n) | BigInt(base + data);
      for (const i of positions) for (const bit of [0, 1]) for (const tag of words) {
        const id = words[(words.indexOf(tag) + 2 + bit) % words.length];
        bytes.fill(0x5c);
        bytes.writeBigInt64LE(i, out + 21);
        bytes[out + 29] = bit;
        const expected = Buffer.from(bytes);
        assert.deepEqual(verify(base + out, slice), {data: base + data, length: n});
        if (i < 0n) {
          // The signed comparison passes but the subsequent bounds check fails.
          assert.throws(() => call(base + out, slice, tag, id), {message: "unexpected import call abort"});
          traps++;
        } else {
          if (i < length) {
            const event = (BigInt.asUintN(32, tag) << 32n) | BigInt.asUintN(32, id);
            expected.writeBigUInt64LE(event, data + 8 * Number(i));
            expected.writeBigInt64LE(i + 1n, out + 21);
            stores++;
          } else {
            expected[out + 29] = 1;
            full++;
          }
          assert.equal(call(base + out, slice, tag, id), undefined);
        }
        assert.ok(bytes.equals(expected), JSON.stringify({n, out, data, cursor: String(i), bit, tag: String(tag)}));
      }
    }
  }
  assert.ok(stores && full && traps);
  console.log("life_prep_ev matched", {stores, full, traps});
}
