import assert from "node:assert/strict";
import { checkStores } from "../tools/receiver.mjs";

// A serial pass sets one bit in a node. A worker saves the node's index in
// its slice, or requests a serial pass when that is full. Compare all of
// memory, so a write to the other record cannot pass.
export function boundProven(name, call, memory, signature, wasm) {
  const p = 111, sink = 611, header = 811, nodes = 907, proofs = 1403, stride = 64, size = 3;
  const bytes = Buffer.from(memory.buffer, 0, 1536);
  assert.deepEqual(signature.stores, [0, 1]);
  const verify = (pointers = [p, sink]) =>
    checkStores({signature, wasm}, memory, pointers, {addresses: [{nodes}, {proofs}]});
  const min = -(1n << 63n);
  const counts = {marked: 0, saved: 0, full: 0, traps: 0};
  for (const serial of [0, 1]) for (const need of [0, 1]) for (const slots of [0, 1, 3]) {
    for (const used of [0n, 1n, 2n, 3n, 4n, -1n, min, 1n << 32n]) {
      for (const node of [0n, 2n, 3n, -1n, min, 1n << 32n]) for (const flags of [0n, 1n << 14n, -1n, min | 5n]) {
        bytes.fill(0x67);
        bytes.writeUInt32LE(header, p + 16);
        bytes.fill(0, header, header + 24);
        bytes.writeUInt32LE(nodes, header);
        bytes.writeUInt32LE(size, header + 4);
        for (let i = 0; i < size; i++) bytes.writeBigInt64LE(flags, nodes + i * stride + 8);
        bytes.writeUInt32LE(proofs, sink);
        bytes.writeUInt32LE(slots, sink + 4);
        bytes.writeBigInt64LE(used, sink + 8);
        bytes[sink + 16] = serial;
        bytes[sink + 17] = need;
        verify();
        const expected = Buffer.from(bytes);
        const traps = serial ? node < 0n || node >= size : used < 0n;
        if (traps) {
          assert.throws(() => call(p, sink, node));
          counts.traps++;
        } else {
          if (serial) {
            expected.writeBigInt64LE(flags | 1n << 14n, nodes + Number(node) * stride + 8);
            counts.marked++;
          } else if (used >= slots) {
            expected[sink + 17] = 1;
            counts.full++;
          } else {
            expected.writeBigInt64LE(node, proofs + Number(used) * 8);
            expected.writeBigInt64LE(used + 1n, sink + 8);
            counts.saved++;
          }
          call(p, sink, node);
        }
        assert.deepEqual(bytes, expected);
      }
    }
  }
  assert.throws(() => verify([p, p + 8]), /overlaps/);
  bytes.writeUInt32LE(sink + 8, sink);
  assert.throws(() => checkStores({signature, wasm}, memory, [p, sink]), /proofs payload overlaps/);
  for (const count of Object.values(counts)) assert(count > 0);
  console.log(name, "passed", JSON.stringify(counts), "and two bad frames");
}
