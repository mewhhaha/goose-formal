import assert from "node:assert/strict";

// Two arrays belong to one record. Check the entire memory after each
// call, so a store through the wrong header cannot go unnoticed.
export function pairWrites(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1]);
  const [first, second] = projected.observed.map(f => f.offset);
  const owner = 256, words = 4096, groups = 8192, count = 130;
  const mask = 0xffffffffffffffffn;
  const samples = [0n, 1n, 3n, 1n << 63n, mask, 0x829e5174f0a3bc6dn];
  const header = (at, data, length) => {
    body.fill(0, at, at + 24);
    body.writeUInt32LE(data, at);
    body.writeUInt32LE(length, at + 4);
  };
  const saved = Buffer.from(body);
  let updates = 0, kept = 0, faults = 0;
  for (const [n, m] of [[count, 3], [count, 1], [2, 1], [1, 0], [0, 1]]) {
    for (const word of [0n, 1n, 63n, 64n, 129n, 130n, -1n, 1n << 32n, -(1n << 63n)]) for (const old of samples) {
      for (const bit of samples) {
        body.set(saved);
        body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
        body.fill(0xa5, words - 8, groups + 64);
        header(owner + first, words, n);
        header(owner + second, groups, m);
        const i = Number(word), j = Number(word >> 6n), group = 1n << (word & 63n);
        for (let k = 0; k < n; ++k) body.writeBigUInt64LE(old ^ BigInt(k === i ? 0 : k), words + 8 * k);
        for (let k = 0; k < m; ++k) body.writeBigUInt64LE(mask ^ BigInt(k), groups + 8 * k);
        const invoke = () => call(owner, word, BigInt.asIntN(64, bit), BigInt.asIntN(64, group));
        const inside = word >= 0n && i < n;
        const next = name === "mark" ? old | bit : old & ~bit;
        const touched = name === "mark" || next === 0n;
        if (!inside || touched && j >= m) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          ++faults;
          continue;
        }
        const expected = Buffer.from(body);
        expected.writeBigUInt64LE(next, words + 8 * i);
        if (touched) {
          const prior = expected.readBigUInt64LE(groups + 8 * j);
          expected.writeBigUInt64LE(name === "mark" ? prior | group : prior & ~group & mask, groups + 8 * j);
        } else ++kept;
        assert.equal(invoke(), undefined);
        assert(body.equals(expected));
        ++updates;
      }
    }
  }
  assert(updates && faults && (name === "mark" || kept));
  console.log(`${name} passed ${updates} paired updates, ${kept} with the summary kept, and ${faults} bound faults.`);
}
