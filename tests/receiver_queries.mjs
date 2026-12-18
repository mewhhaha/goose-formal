import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// A fault in the second call must not undo the first store.
// Compare the whole observed region, including all untouched rows.
export function receiverQueries(name, call, memory, signature, wasm) {
  const c = 117, header = 207, data = 301;
  const bytes = Buffer.from(memory.buffer, 0, 512);
  let count = 0, faults = 0;
  for (const n of [0, 1, 3]) {
    const keys = [-1n, 0n, 1n, 2n, 3n, 1n << 32n];
    const tags = name === "select_key" ? [0n] : [0n, 1n, 2n, -1n, 1n << 48n];
    for (const i of keys) for (const j of keys) for (const b of [0, 1]) for (const v of tags) {
      bytes.fill(0x67, c - 1, data + 25);
      bytes.writeUInt32LE(header, c);
      bytes.writeUInt32LE(data, header);
      bytes.writeUInt32LE(n, header + 4);
      bytes.writeUInt32LE(3, header + 8);
      bytes.fill(0, header + 12, header + 24);
      const expected = Buffer.from(bytes);
      const put = (key, tag) => {
        if (key < 0n || key >= BigInt(n)) return false;
        expected.writeBigInt64LE(tag, data + Number(key) * 8);
        return true;
      };
      const select = name === "select_key";
      const result = select ? b : Number(b && v === 1n);
      const ok = select ? put(i, 1n) && (b || put(j, 2n)) :
        (!b || put(i, v)) && put(j, result ? 2n : 3n);
      const run = () => select ? call(c, i, j, b) : call(c, i, j, v, b);
      checkReceiver({signature, wasm}, memory, c, {addresses: {rows: data}});
      if (ok) {
        assert.equal(run(), result);
        ++count;
      } else {
        assert.throws(run, /unreachable|unexpected import call/);
        ++faults;
      }
      assert(bytes.equals(expected), `${name} rows=${n} first=${i} second=${j} tag=${v} flag=${b}`);
    }
  }
  console.log(`${name} checked ${count} returns and ${faults} traps with row contents`);
}
