import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// A record at index 13 can reference a compact scalar or a relative
// reference with no stored length. Padded fields occupy no bytes here.
export function byteRecord(call, memory, programTables, signature, wasm) {
  const [freeze] = signature.globals;
  assert.equal(freeze.name, "cg_type_memos_frozen");
  const tag = 14n * 65536n;
  const pad = 1n << 19n;
  const root = 1n << 43n;
  const field = (type, next = -1, flags = 0n) => ({kind: 3, type, next, flags});
  const chain = n => Array.from({length: n}, (_, i) =>
    field(i === n - 1 ? 2 : 3, i === n - 1 ? -1 : i + 1));
  let hits = 0, misses = 0, traps = 0, writes = 0, early = 0;

  // 'answer' describes the uncached result, independently of the payload.
  // Never run an unbounded cyclic miss on the native Wasm function.
  function exercise(nodes, answer, {first = 0, declaration = -1, onlyHit = false} = {}) {
    const types = Array.from({length: 16}, () => ({kind: 0, length: -1, storage: 0}));
    types[1].storage = 1;
    types[2] = {kind: 7, length: 0, storage: 0};
    types[3] = {kind: 7, length: 1, storage: 0};
    types[4] = {kind: 7, length: -1, storage: 0};
    types[5] = {kind: 8, length: 0, storage: 0};
    types[12] = {kind: 8, declaration: 9999, first: 9999, memo: tag - 65536n + 3n};
    types[13] = {kind: 8, first, declaration, memo: 0n};
    const {p, bytes, readOnly} = programTables(nodes, types, []);
    const address = k => bytes.readUInt32LE(bytes.readUInt32LE(p + k));
    const addresses = {nodes: address(16), types: address(20)};
    const at = addresses.types + 13 * 180 + 152;
    for (const frozen of [0, 1]) {
      bytes[freeze.address] = frozen;
      const layout = checkReceiver({signature, wasm}, memory, p, {addresses});
      assert.deepEqual(layout.map(t => [t.name, t.writable, t.stride]), [["nodes", false, 64], ["types", true, 180]]);
      readOnly(() => {
        for (const id of [-1n << 63n, -1n, 0n, 12n, 14n, 16n, 1n << 32n, (1n << 63n) - 1n]) {
          assert.equal(call(p, id), 0);
          ++early;
        }
        for (const old of [tag + 1n, tag + 3n, tag + 0xfffdn, tag + 0xffffn, 0n, -1n, tag,
                           tag + 0xaaa8n, tag + 0xfffen, tag + 65539n, tag - 1n, 1n << 62n]) {
          const fresh = old >= tag && old < tag + 65536n;
          const hit = fresh && (old % 2n === 1n);
          if (!hit && onlyHit) continue;
          bytes.writeBigInt64LE(old, at);
          if (!hit && answer === null) {
            assert.throws(() => call(p, 13n), /unreachable|unexpected import call/);
            assert.equal(bytes.readBigInt64LE(at), old);
            ++traps;
          } else {
            const expected = hit ? Number(old % 4n === 3n) : answer;
            const base = fresh ? old - old % 4n : tag;
            const memo = hit || frozen ? old : base + BigInt(1 + 2 * expected);
            assert.equal(call(p, 13n), expected);
            assert.equal(bytes.readBigInt64LE(at), memo);
            if (hit) ++hits;
            else ++misses;
            if (memo !== old) {
              ++writes;
              // Read the newly populated slot without changing memory again.
              assert.equal(call(p, 13n), expected);
              assert.equal(bytes.readBigInt64LE(at), memo);
            }
          }
          bytes.writeBigInt64LE(0n, at);
        }
      });
    }
  }

  exercise([], 0, {first: -1});
  exercise([], 0, {first: -1n << 63n});
  exercise([field(1)], 1);
  exercise([field(2)], 1);
  exercise([field(3)], 0);
  exercise([field(4)], 0);
  exercise([field(5)], 0);
  exercise([field(1, -1, pad)], 0);
  exercise([field(1, -1, pad - 1n)], 1);
  exercise([field(1, 1, -1n), field(3), field(2)], 0);
  exercise([field(2, 1, pad), field(1)], 1);
  exercise([field(1, 55), field(4, 2), field(2, 0)], 1, {first: 1});
  exercise([field(-1, 1), field(-2147483648, 2), field(2147483647, -2147483648)], 0);
  for (const n of [2, 7, 63, 512]) {
    const cells = chain(n);
    exercise(cells, 1);
    cells[n - 1].flags = pad;
    exercise(cells, 0);
  }
  for (const kind of [4, 5, 6]) for (const flags of [root, root - 1n, -1n]) {
    exercise([field(1), {kind, flags}], Number(kind !== 5 || flags === root - 1n), {declaration: 1});
  }
  exercise([{kind: 5, flags: root}], 0, {declaration: 0, first: 9});
  exercise([], null, {first: 1});
  exercise([field(1)], null, {declaration: 8});
  exercise([field(4, 1)], null);
  exercise([field(1, 0)], null, {declaration: 17, onlyHit: true});
  exercise([field(4, 0)], null, {onlyHit: true});
  console.log("cg_byte_record passed", {early, hits, misses, writes, traps});
}
