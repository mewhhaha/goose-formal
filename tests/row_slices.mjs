// Walk record slices at the end of memory and compare with the declared rows.
import assert from "node:assert/strict";

const STRIDE = 32;

function killed(rows, first, field) {
  for (let at = first, left = rows.length + 1; at >= 0n; --left) {
    if (at >= BigInt(rows.length)) return null; // the bounds check aborts
    assert(left > 0, "the test needs an acyclic path");
    const row = rows[Number(at)];
    if (row.field === field) return 1;
    at = row.next;
  }
  return 0;
}

export function rowSlices(name, call, {memory, a}) {
  const buffer = memory.buffer;
  const bytes = Buffer.from(buffer);
  const top = (1n << 63n) - 1n;
  let cases = 0, aborts = 0;
  for (const n of [0, 1, 2, 9, 130]) {
    const base = bytes.length - n * STRIDE;
    const last = BigInt(n);
    // The checked compiler only links backwards. The theorem also covers
    // links that point forward, as long as the path ends.
    const shapes = [
      i => BigInt(i) - 1n,
      i => i % 7 ? BigInt(i >> 1) : -(1n << 63n),
      i => i + 1 < n ? BigInt(i + 1) : -7n,
      i => i ? BigInt(i) - 1n : last,             // leaves the slice
      i => i ? BigInt(i) - 1n : 1n << 32n,        // only the low half is in range
    ];
    for (const link of shapes) {
      const rows = Array.from({length: n}, (_, i) => ({field: BigInt(i % 5) << 31n, next: link(i)}));
      bytes.fill(0x5b, base);
      rows.forEach((row, i) => {
        bytes.writeBigInt64LE(row.field, base + i * STRIDE);
        bytes.writeBigInt64LE(row.next, base + i * STRIDE + 8);
      });
      const before = Buffer.from(bytes);
      const slice = (last << 32n) | BigInt(base);
      for (const first of [-top - 1n, -1n, 0n, 1n, last >> 1n, last - 1n, last, 1n << 32n, top]) {
        for (const field of [0n, 1n << 31n, 4n << 31n, 1n, -1n, top]) {
          const answer = killed(rows, first, field);
          if (answer === null) {
            assert.throws(() => call(slice, first, field), /unreachable|unexpected import call/);
            ++aborts;
          } else {
            assert.equal(call(slice, first, field), answer);
            ++cases;
          }
          a.value = 0;
        }
      }
      assert.equal(memory.buffer, buffer);
      assert(bytes.equals(before));
    }
  }
  assert(cases && aborts);
  console.log(name, cases, "walks and", aborts, "bounds aborts passed");
}
