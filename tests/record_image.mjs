import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// Ask whether a record owns storage through its tail. Every record on
// the way stores two answers in one word: predicate zero for the byte
// record, then predicate two for the image.
export function recordImage(call, memory, programTables, signature, wasm) {
  const [freeze] = signature.globals;
  assert.equal(freeze.name, "cg_type_memos_frozen");
  const own = i => BigInt(i + 1) << 16n;
  const flags = (predicate, answer) => (answer ? 3n : 1n) << BigInt(2 * predicate);
  const memo = (i, ...answers) => own(i) | answers.reduce((word, [predicate, answer]) => word | flags(predicate, answer), 0n);
  let runs = 0, traps = 0, writes = 0;

  // An independent reading of the source. It returns null for a trap
  // and changes 'words' as far as the program gets.
  function expected(nodes, types, words, id, frozen) {
    if (id < 13n || id >= BigInt(types.length)) return 0;
    const i = Number(id), type = types[i];
    if (type.kind !== 8) return 0;
    const read = predicate => words[i] >> 16n === BigInt(i + 1) ? words[i] >> BigInt(2 * predicate) & 3n : 0n;
    const write = (predicate, answer) => {
      if (frozen) return;
      const old = words[i] >> 16n === BigInt(i + 1) ? words[i] : own(i);
      words[i] = old & ~(3n << BigInt(2 * predicate)) | flags(predicate, answer);
    };
    let bytes = read(0);
    if (!(bytes & 1n)) {
      if (type.first >= nodes.length) return null;
      const answer = type.first >= 0 && types[nodes[type.first].type]?.storage === 1;
      write(0, answer);
      bytes = answer ? 3n : 1n;
    }
    if (bytes === 3n || type.tail < 0) return 0;
    const known = read(2);
    if (known & 1n) return Number(known >> 1n);
    if (type.tail >= nodes.length) return null;
    const next = nodes[type.tail].type, tail = types[next];
    let answer;
    if (tail?.kind === 5) answer = tail.array === 1 || tail.array === 2 && tail.count < 0;
    else answer = tail?.kind === 9 && (BigInt(tail.flags ?? 0) & 1n << 31n) !== 0n;
    if (!answer && tail?.kind !== 5) {
      answer = expected(nodes, types, words, BigInt(next), frozen);
      if (answer === null) return null;
    }
    write(2, answer);
    return answer ? 1 : 0;
  }

  function exercise(nodes, changes, id, answer) {
    const types = Array.from({length: 24}, () =>
      ({kind: 0, first: -1, declaration: -1, count: 0, array: 0, tail: -1, length: -1, storage: 0, flags: 0, memo: 0n}));
    types[1].storage = 1;
    for (const [i, change] of Object.entries(changes)) Object.assign(types[i], change);
    const {p, bytes, readOnly} = programTables(nodes, types, []);
    const address = k => bytes.readUInt32LE(bytes.readUInt32LE(p + k));
    const addresses = {nodes: address(16), types: address(20)};
    const layout = checkReceiver({signature, wasm}, memory, p, {addresses});
    assert.deepEqual(layout.map(t => [t.name, t.writable, t.stride]), [["nodes", false, 64], ["types", true, 180]]);
    const slot = i => addresses.types + 180 * i + 152;
    for (const frozen of [true, false]) {
      bytes[freeze.address] = frozen ? 1 : 0;
      readOnly(() => {
        const old = types.map((_, i) => bytes.readBigInt64LE(slot(i)));
        const words = old.slice();
        // The second call reads the answers that the first one stored.
        for (let again = 0; again < 2; ++again) {
          const result = expected(nodes, types, words, BigInt(id), frozen);
          if (answer !== undefined) assert.equal(result, answer);
          if (result === null) {
            assert.throws(() => call(p, BigInt(id)), /unreachable|unexpected import call/);
            ++traps;
          } else {
            assert.equal(call(p, BigInt(id)), result);
            ++runs;
          }
          types.forEach((_, i) => assert.equal(bytes.readBigInt64LE(slot(i)), words[i], `memo of type ${i}`));
        }
        types.forEach((_, i) => {
          if (words[i] !== old[i]) ++writes;
          bytes.writeBigInt64LE(old[i], slot(i));
        });
      });
    }
    bytes[freeze.address] = 0;
  }

  const link = type => ({kind: 3, type, next: -1, flags: 0n});
  const struct = (tail, more = {}) => ({kind: 8, tail, ...more});
  const array = (kind, count = 0) => ({kind: 5, array: kind, count});
  const image = 1n << 31n;
  for (const id of [-1n << 63n, -1n, 0n, 12n, 24n, 1n << 32n, (1n << 63n) - 1n]) exercise([], {}, id, 0);
  for (const kind of [0, 1, 5, 9, -1]) exercise([], {13: {kind, array: 1, flags: image}}, 13, 0);

  // The tail type settles the answer, for the record and for one that
  // holds it as its own tail.
  const tails = [[array(0), 0], [array(1), 1], [array(2), 0], [array(2, -1), 1], [array(3), 0], [array(4), 0],
                 [{kind: 9, flags: image}, 1], [{kind: 9, flags: image - 1n}, 0], [{kind: 9, flags: -1n}, 1], [{kind: 4, array: 1}, 0]];
  for (const [tail, answer] of tails) {
    exercise([link(15)], {13: struct(0), 15: tail}, 13, answer);
    exercise([link(14), link(15)], {13: struct(0), 14: struct(1), 15: tail}, 13, answer);
    exercise([link(2)], {13: struct(0), 2: tail}, 13, answer);
  }
  exercise([link(15)], {12: struct(0), 15: array(1)}, 12, 0);
  exercise([link(-1)], {13: struct(0)}, 13, 0);
  exercise([link(24)], {13: struct(0)}, 13, 0);
  exercise([], {13: struct(-1)}, 13, 0);
  exercise([link(14), link(1)], {13: struct(0), 14: struct(99, {first: 1})}, 13, 0);

  // Cached answers win over the fields. A word that belongs to another
  // row counts for nothing.
  exercise([], {13: struct(99, {memo: memo(13, [0, false], [2, true])})}, 13, 1);
  exercise([], {13: struct(99, {memo: memo(13, [0, false], [2, false])})}, 13, 0);
  exercise([link(15)], {13: struct(0, {memo: memo(12, [0, true], [2, false])}), 15: array(1)}, 13, 1);
  exercise([link(15)], {13: struct(0, {memo: memo(13, [1, true])}), 15: array(1)}, 13, 1);

  // A failed read below a record keeps the answers stored before it.
  exercise([], {13: struct(0)}, 13, null);
  exercise([link(14)], {13: struct(0), 14: struct(1)}, 13, null);
  exercise([link(14)], {13: struct(0), 14: struct(0, {first: 7})}, 13, null);

  for (const n of [3, 9]) {
    const nodes = Array.from({length: n}, (_, i) => link(14 + i));
    const changes = {[13 + n]: array(1)};
    for (let i = 0; i < n; ++i) changes[13 + i] = struct(i);
    exercise(nodes, changes, 13, 1);
    changes[12 + n] = struct(-1);
    exercise(nodes, changes, 13, 0);
  }

  // Random chains. Each tail names a later type, so that every chain ends.
  let seed = 344;
  const pick = n => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0, (seed >>> 16) % n);
  for (let trial = 0; trial < 300; ++trial) {
    const nodes = [link(1)], changes = {};
    for (let i = 13; i < 22; ++i) {
      const kind = pick(8);
      if (kind > 3) {
        nodes.push(link(i + 1 + pick(3)));
        const words = [0n, memo(i, [0, false]), memo(i, [0, pick(2)], [2, pick(2)]), memo(i + 1, [0, true], [2, true]), -1n];
        changes[i] = struct([nodes.length - 1, nodes.length - 1, nodes.length - 1, nodes.length - 1, -1, 99][pick(6)],
                            {first: [-1, -1, -1, 0][pick(4)], memo: words[pick(5)]});
      } else changes[i] = kind === 3 ? {kind: 9, flags: BigInt(pick(2)) << 31n} : array(pick(5), pick(2) - 1);
    }
    exercise(nodes, changes, 13 + pick(5));
  }
  console.log("cg_record_image passed", {runs, traps, writes});
}
