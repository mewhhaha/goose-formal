// The local write cursor only moves forward. Keep the discarded tail
// intact and compare the header, pool and every byte of the input page.
import assert from "node:assert/strict";

export function freshRemove(call, memory) {
  const base = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, base, 65536);
  const record = 13, header = record + 1872, pool = 3077, data = 4111;
  let cases = 0, shorter = 0, same = 0;
  for (const n of [0, 1, 2, 3, 7, 31, 64, 65, 257, 1024, 4096]) {
    for (const node of [-1n, -(1n << 63n), 0n, 1n, (1n << 63n) - 1n]) {
      for (const mode of ["none", "first", "last", "alternate", "all", "runs"]) {
        const remove = i => mode === "first" && i === 0 || mode === "last" && i === n - 1
          || mode === "alternate" && i % 2 === 0 || mode === "all" || mode === "runs" && i % 7 < 3;
        const rows = Array.from({length: n}, (_, i) => remove(i) ? node : BigInt(i + 2));
        bytes.fill(0xa7);
        bytes.fill(0, header, header + 24);
        bytes.writeUInt32LE(base + data, header);
        bytes.writeUInt32LE(n, header + 4);
        bytes.writeUInt32LE(base + pool, header + 8);
        bytes.fill(0, pool, pool + 16);
        bytes.writeUInt32LE(base + data + 8 * n, pool);
        bytes.writeUInt32LE(base + data, pool + 8);
        rows.forEach((v, i) => bytes.writeBigInt64LE(v, data + 8 * i));

        const expected = Buffer.from(bytes);
        const kept = node < 0n ? rows : rows.filter(v => v !== node);
        kept.forEach((v, i) => expected.writeBigInt64LE(v, data + 8 * i));
        expected.writeUInt32LE(kept.length, header + 4);
        expected.writeUInt32LE(base + data + 8 * kept.length, pool);
        assert.equal(call(base + record, node), undefined);
        assert.equal(Buffer.compare(bytes, expected), 0, `remove ${node} from ${n} (${mode})`);
        if (kept.length < n) shorter++;
        else same++;
        cases++;
      }
    }
  }
  assert(shorter && same);
  console.log("lin_fresh_remove matched", cases, "pages", {shorter, same});
}
