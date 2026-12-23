import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// Follow the tail of each struct to a growing array. Each struct on the
// way also stores its byte-record answer, unless the memos are frozen.
export function frameOwner(call, memory, programTables, signature, wasm) {
  const [freeze] = signature.globals;
  assert.equal(freeze.name, "cg_type_memos_frozen");
  const memo = (id, answer) => BigInt(id + 1) * 65536n + (answer ? 3n : 1n);
  let runs = 0, traps = 0, writes = 0;

  // 'visited' lists the structs that the walk asks about, in order,
  // with the byte-record answer of each. 'answer' is null for a trap.
  function exercise(nodes, changes, id, answer, visited) {
    const types = Array.from({length: 24}, () =>
      ({kind: 0, first: -1, declaration: -1, count: 0, array: 0, tail: -1, length: -1, storage: 0, memo: 0n}));
    types[1].storage = 1;
    for (const [i, change] of Object.entries(changes)) Object.assign(types[i], change);
    const {p, bytes, readOnly} = programTables(nodes, types, []);
    const address = k => bytes.readUInt32LE(bytes.readUInt32LE(p + k));
    const addresses = {nodes: address(16), types: address(20)};
    const layout = checkReceiver({signature, wasm}, memory, p, {addresses});
    assert.deepEqual(layout.map(t => [t.name, t.writable, t.stride]), [["nodes", false, 64], ["types", true, 180]]);
    const slot = i => addresses.types + 180 * i + 152;
    for (const frozen of [1, 0]) {
      bytes[freeze.address] = frozen;
      readOnly(() => {
        const old = types.map((_, i) => bytes.readBigInt64LE(slot(i)));
        const expected = old.slice();
        if (!frozen) for (const [i, yes] of visited) expected[i] = memo(i, yes);
        // The second call reads the answers that the first one stored.
        for (let again = 0; again < 2; ++again) {
          if (answer === null) {
            assert.throws(() => call(p, BigInt(id)), /unreachable|unexpected import call/);
            ++traps;
          } else {
            assert.equal(call(p, BigInt(id)), answer);
            ++runs;
          }
          types.forEach((_, i) => assert.equal(bytes.readBigInt64LE(slot(i)), expected[i], `memo of type ${i}`));
        }
        types.forEach((_, i) => {
          if (expected[i] !== old[i]) ++writes;
          bytes.writeBigInt64LE(old[i], slot(i));
        });
      });
    }
    bytes[freeze.address] = 0;
  }

  const link = type => ({kind: 3, type, next: -1, flags: 0n});
  const struct = (tail, more = {}) => ({kind: 8, tail, ...more});
  const array = (kind, count = 0) => ({kind: 5, array: kind, count});
  for (const id of [-1n << 63n, -1n, 0n, 1n, 24n, 1n << 32n, (1n << 63n) - 1n]) exercise([], {}, id, 0, []);

  // Without a struct the answer comes from the first type alone. The
  // outer kind test already says no, even for a growing array.
  for (const kind of [0, 1, 2, 3, 4, 5, -1]) exercise([], {13: array(kind, -1)}, 13, 0, []);

  for (const [kind, count, answer] of [[0, 0, 0], [1, 0, 0], [2, 0, 0], [2, -1, 0], [3, 0, 1], [4, 0, 1], [3, -1, 1],
                                       [5, 0, 0], [-1, 0, 0]]) {
    exercise([link(15)], {13: struct(0), 15: array(kind, count)}, 13, answer, [[13, false]]);
    exercise([link(14), link(15)], {13: struct(0), 14: struct(1), 15: array(kind, count)}, 13, answer,
             [[13, false], [14, false]]);
  }

  // The array test also needs an ID of at least 13. Struct IDs below
  // that never store an answer.
  exercise([link(12)], {13: struct(0), 12: array(3)}, 13, 0, [[13, false]]);
  exercise([link(15)], {12: struct(0), 15: array(3)}, 12, 1, []);
  exercise([link(15)], {13: struct(0), 15: {...array(3), kind: 4}}, 13, 0, [[13, false]]);
  exercise([link(-1)], {13: struct(0)}, 13, 0, [[13, false]]);
  exercise([link(24)], {13: struct(0)}, 13, 0, [[13, false]]);

  // A missing tail and a byte record both stop the walk. The latter
  // returns before its tail is read.
  exercise([], {13: struct(-1)}, 13, 0, [[13, false]]);
  exercise([link(14)], {13: struct(0), 14: struct(-1n << 63n)}, 13, 0, [[13, false], [14, false]]);
  exercise([link(1)], {13: struct(99, {first: 0})}, 13, 0, [[13, true]]);
  exercise([link(14), link(1)], {13: struct(0), 14: struct(99, {first: 1})}, 13, 0, [[13, false], [14, true]]);

  // A cached answer wins over the fields. Its word stays as it was.
  exercise([link(15), link(1)], {13: struct(0, {first: 1, memo: memo(13, false)}), 15: array(3)}, 13, 1, [[13, false]]);
  exercise([link(15)], {13: struct(0, {memo: memo(13, true)}), 15: array(3)}, 13, 0, [[13, true]]);

  // The answer for the first struct is stored even if a later read
  // stops the program.
  exercise([], {13: struct(0)}, 13, null, [[13, false]]);
  exercise([link(14)], {13: struct(0), 14: struct(1)}, 13, null, [[13, false], [14, false]]);
  exercise([link(14)], {13: struct(0), 14: struct(0, {first: 7})}, 13, null, [[13, false]]);

  for (const n of [2, 5, 9]) {
    const nodes = Array.from({length: n}, (_, i) => link(14 + i));
    const changes = {[13 + n]: array(4)};
    for (let i = 0; i < n; ++i) changes[13 + i] = struct(i);
    const visited = Array.from({length: n}, (_, i) => [13 + i, false]);
    exercise(nodes, changes, 13, 1, visited);
    changes[12 + n] = struct(-1);
    exercise(nodes, changes, 13, 0, visited);
  }
  console.log("cg_frame_owner passed", {runs, traps, writes});
}
