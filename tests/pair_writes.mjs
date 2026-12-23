import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// Two arrays belong to one record. Check the entire memory after each
// call, so a store through the wrong header cannot go unnoticed.
export function pairWrites(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, words = 4096, groups = 8192, keys = 12288, count = 130;
  const mask = 0xffffffffffffffffn;
  const samples = [0n, 1n, 3n, 1n << 63n, mask, 0x829e5174f0a3bc6dn];
  // release also borrows a key. Only the middle one is global.
  const release = name === "release";
  const flags = [0, 1, 0], cells = release ? [0n, 1n, 2n, 3n, -1n, 1n << 32n] : [0n];
  const header = (field, data, length) => {
    const start = owner + field.offset;
    body.fill(0, start, start + 24);
    body.writeUInt32LE(data, start);
    body.writeUInt32LE(length, start + 4);
  };
  const saved = Buffer.from(body);
  const receipt = {signature, wasm: {}};
  let updates = 0, kept = 0, shared = 0, faults = 0;
  for (const cell of cells) for (const [n, m] of [[count, 3], [count, 1], [2, 1], [1, 0], [0, 1]]) {
    for (const word of [0n, 1n, 63n, 64n, 129n, 130n, -1n, 1n << 32n, -(1n << 63n)]) for (const old of samples) {
      for (const bit of samples) {
        body.set(saved);
        body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
        body.fill(0xa5, words - 8, keys + 64);
        header(at.words, words, n);
        header(at.groups, groups, m);
        if (release) {
          const {stride, columns} = at.keys.table;
          header(at.keys, keys, flags.length);
          flags.forEach((flag, k) => body.writeUInt8(flag, keys + stride * k + columns[0].offset));
        }
        const i = Number(word), j = Number(word >> 6n), group = 1n << (word & 63n);
        for (let k = 0; k < n; ++k) body.writeBigUInt64LE(old ^ BigInt(k === i ? 0 : k), words + 8 * k);
        for (let k = 0; k < m; ++k) body.writeBigUInt64LE(mask ^ BigInt(k), groups + 8 * k);
        const masks = [word, BigInt.asIntN(64, bit), BigInt.asIntN(64, group)];
        const invoke = () => release ? call(owner, cell, ...masks) : call(owner, ...masks);
        const inside = word >= 0n && i < n && cell >= 0n && cell < flags.length;
        const next = name === "mark" ? old | bit : old & ~bit;
        const global = release && flags[Number(cell)] === 1;
        const touched = name === "mark" || next === 0n && !global;
        if (!inside || touched && j >= m) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          ++faults;
          continue;
        }
        const expected = Buffer.from(body);
        if (release) expected.writeBigInt64LE(word, owner + at.last.offset);
        expected.writeBigUInt64LE(next, words + 8 * i);
        if (touched) {
          const prior = expected.readBigUInt64LE(groups + 8 * j);
          expected.writeBigUInt64LE(name === "mark" ? prior | group : prior & ~group & mask, groups + 8 * j);
        } else ++kept;
        if (next === 0n && global) ++shared;
        checkReceiver(receipt, memory, owner, {addresses: {words, groups, keys}});
        assert.equal(invoke(), undefined);
        assert(body.equals(expected));
        ++updates;
      }
    }
  }
  // Overlapping payloads would break the disjointness the proof assumes.
  header(at.words, words, 4);
  header(at.groups, words + 24, 1);
  assert.throws(() => checkReceiver(receipt, memory, owner), /groups payload overlaps words payload/);
  assert(updates && faults && (name === "mark" || kept) && (!release || shared));
  console.log(`${name} passed ${updates} paired updates, ${kept} with the summary kept, and ${faults} bound faults.`);
}
