import assert from "node:assert/strict";
import { checkStores } from "../tools/receiver.mjs";

// A worker appends a tagged row behind its patches. Any other caller
// writes one byte of the module's memo. Compare all of memory after a call.
export function scanRegion(name, call, memory, signature, wasm) {
  const m = 1111, ps = 611, header = 811, memo = 907, patches = 1003;
  const bytes = Buffer.from(memory.buffer, 0, 1536);
  assert.deepEqual(signature.stores, [0, 1]);
  const addresses = [{region_memo: memo}, {patches}];
  const verify = (pointers = [m, ps]) => checkStores({signature, wasm}, memory, pointers, {addresses});
  const nodes = [0n, 1n, 4n, 5n, -1n, -(1n << 63n), 1n << 32n, (1n << 60n) + 3n];
  const counts = {recorded: 0, full: 0, stored: 0, traps: 0};
  for (const size of [0, 1, 5]) for (const rows of [0, 1, 4]) {
    for (const [cap, len] of [[0n, 0n], [2n, 1n], [3n, 1n], [4n, 0n], [2n, 4n], [-1n, 1n], [-3n, 1n]]) {
      for (const worker of [0, 1]) for (const over of [0, 1]) for (const node of nodes) for (const value of [0, 1, 2, 128, 255]) {
        bytes.fill(0x67);
        bytes.writeUInt32LE(header, m + 226);
        bytes.fill(0, header, header + 24);
        bytes.writeUInt32LE(memo, header);
        bytes.writeUInt32LE(size, header + 4);
        bytes.writeUInt32LE(patches, ps + 76);
        bytes.writeUInt32LE(rows, ps + 80);
        bytes.writeBigInt64LE(cap, ps + 84);
        bytes.writeBigInt64LE(len, ps + 100);
        bytes[ps + 109] = over;
        bytes[ps + 110] = worker;
        assert.deepEqual(verify().map(t => [t.name, t.rows, t.stride, t.writable]),
          [["region_memo", size, 1, true], ["patches", rows, 8, true]]);
        const expected = Buffer.from(bytes);
        const run = () => call(m, ps, node, value);
        const at = cap + len;
        if (worker ? at !== BigInt(rows) && (at < 0n || at > BigInt(rows)) : node < 0n || node >= size) {
          assert.throws(run, /unreachable|unexpected import call/);
          counts.traps++;
        } else {
          if (!worker) {
            expected[memo + Number(node)] = value;
            counts.stored++;
          } else if (at === BigInt(rows)) {
            expected[ps + 109] = 1;
            counts.full++;
          } else {
            expected.writeBigInt64LE(BigInt.asIntN(64, (node << 4n) | BigInt(7 + value)), patches + Number(at) * 8);
            expected.writeBigInt64LE(len + 1n, ps + 100);
            counts.recorded++;
          }
          run();
        }
        assert.deepEqual(bytes, expected);
      }
    }
  }
  bytes.writeUInt32LE(1, header + 4);
  bytes.writeUInt32LE(1, ps + 80);
  verify();
  assert.throws(() => verify([m, m + 8]), /overlaps/);
  assert.throws(() => checkStores({signature, wasm}, memory, [m, ps], {addresses: [{region_memo: patches}, {patches}]}), /wrong payload for region_memo/);
  bytes.writeUInt32LE(ps + 100, header);
  assert.throws(() => checkStores({signature, wasm}, memory, [m, ps]), /region_memo payload overlaps/);
  for (const count of Object.values(counts)) assert(count > 0);
  console.log(name, "passed", JSON.stringify(counts), "and three bad frames");
}
