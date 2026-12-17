import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// A patch owns one packed i64. Only that word, patch_len and overflow
// may change. The inline caller additionally reads the worker flag.
export function scanPatch(name, call, memory, signature, wasm) {
  const direct = name === "cg_scan_patch";
  const record = 111, data = 337;
  const bytes = Buffer.from(memory.buffer, 0, 512);
  const words = [-(1n << 63n), -1n, 0n, 1n, 10n, 16n, 1n << 60n, (1n << 63n) - 1n];
  assert.equal(signature.revision, 9);
  const verify = () => checkReceiver({signature, wasm}, memory, record, {addresses: {patches: data}});
  let writes = 0, full = 0, skips = 0, traps = 0;
  for (const [len, at, cap] of [[0, 0n, 0n], [1, 0n, 1n], [3, 1n, 3n], [3, 2n, 3n],
                                [3, 1n, 1n], [3, 2n, 1n], [0, words[7], words[7]],
                                [0, -1n, -1n], [1, -1n, 0n], [1, 1n << 32n, 0n], [1, 1n, 3n]]) {
    for (const worker of direct ? [1] : [0, 1]) for (const overflow of [0, 1]) {
      for (const index of words) for (const tag of direct ? words : [10n]) {
        bytes.fill(0x67, record - 1, record + 151);
        bytes.fill(0xa6, data - 1, data + 25);
        bytes.writeUInt32LE(data, record + 76);
        bytes.writeUInt32LE(len, record + 80);
        bytes.writeBigInt64LE(cap, record + 84);
        bytes.writeBigInt64LE(at, record + 92);
        bytes[record + 108] = overflow;
        bytes[record + 110] = worker;
        const [table] = verify();
        assert.equal(table.rows, len);
        assert.equal(table.writable, true);
        const run = () => direct ? call(record, tag, index) : call(record, index);
        const expected = Buffer.from(bytes);
        if (!direct && (!worker || index < 0n)) {
          skips++;
        } else if (at === cap) {
          expected[record + 108] = 1;
          full++;
        } else if (at < 0n || at >= len) {
          assert.throws(run, /unreachable|unexpected import call/);
          traps++;
          assert.deepEqual(bytes.subarray(record, record + 150), expected.subarray(record, record + 150));
          continue;
        } else {
          expected.writeBigInt64LE(BigInt.asIntN(64, (index << 4n) | tag), data + Number(at) * 8);
          expected.writeBigInt64LE(at + 1n, record + 92);
          writes++;
        }
        run();
        assert.deepEqual(bytes, expected);
      }
    }
  }
  bytes.writeUInt32LE(record + 92, record + 76);
  assert.throws(() => checkReceiver({signature, wasm}, memory, record), /overlaps/);
  bytes.writeUInt32LE(data, record + 76);
  bytes.writeUInt32LE(0x80000000, record + 80);
  assert.throws(verify, /outside memory/);
  console.log(name, "passed", writes, "writes,", full, "full,", skips, "skipped,", traps, "traps and two bad frames");
}
