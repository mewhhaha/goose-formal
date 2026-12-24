// Compare compiled queries on narrow integers and on an array receiver.
import assert from "node:assert/strict";

const LOW = -(2n ** 31n), HIGH = 2n ** 31n - 1n;
const fits = v => LOW <= v && v <= HIGH;
const ends = [LOW, LOW + 1n, LOW + 2n, -65536n, -3n, -2n, -1n, 0n, 1n, 2n, 65535n, HIGH - 1n, HIGH];

// The last bytes of the text, then bytes that must not be read.
function boundedLength(name, call, instance) {
  const bytes = Buffer.from(instance.exports.memory.buffer), cursor = 1303, text = 1409;
  const words = [0, 1, 255, 65537, 2 ** 31 - 1, 2 ** 31, 2 ** 32 - 1];
  let count = 0;
  for (const word of words) for (let size = 0; size <= 9; size++) {
    bytes.fill(0xa5, cursor - 8, text + 24);
    if (size >= 4) bytes.writeUInt32LE(word, text + size - 4);
    const slice = BigInt.asIntN(64, BigInt(size) << 32n | BigInt(text));
    for (let at = 0; at <= size + 2; at++) {
      for (const [low, high] of [[0n, 2n ** 32n - 1n], [0n, 65537n], [1n, 2n ** 31n], [-5n, -1n], [2n ** 40n, 2n ** 41n]]) {
        bytes.writeBigInt64LE(BigInt(at), cursor);
        const expected = Buffer.from(bytes), found = at + 4 <= size;
        const value = found ? BigInt(expected.readUInt32LE(text + at)) : 0n;
        if (found) expected.writeBigInt64LE(BigInt(at + 4), cursor);
        assert.deepEqual(call(slice, cursor, low, high), [value, Number(found && value >= low && value <= high)]);
        assert(bytes.equals(expected), `${name} at ${at} of ${size}`);
        count++;
      }
    }
  }
  return count;
}

function rebasedIndex(name, call) {
  let count = 0;
  for (const index of ends) for (const base of ends) {
    const want = index < 0n ? index : index + base;
    if (!fits(want)) continue;
    assert.equal(BigInt(call(Number(index), Number(base))), want);
    count++;
  }
  return count;
}

function decodedNode(name, call) {
  let count = 0;
  const bases = [...ends, LOW - HIGH, LOW * 2n, HIGH * 2n];
  for (const code of ends) for (const mod of bases) for (const synth of bases) {
    // Negating the least i32 overflows before the 2 is subtracted.
    if (code === LOW) continue;
    const want = code === -1n ? -1n : code >= 0n ? mod + code : synth - code - 2n;
    if (!fits(want)) continue;
    assert.equal(BigInt(call(Number(code), mod, synth)), want);
    count++;
  }
  return count;
}

function inlineReceiver(name, call, programTables) {
  // Rows from 13 on have every array kind, then a record and an array of a fixed length.
  const types = Array.from({length: 13}, () => ({kind: 5, array: 1, count: -1}));
  for (const count of [-1, 0, 7]) for (let array = 0; array < 6; array++) types.push({kind: 5, array, count});
  types.push({kind: 6, array: 1, count: -1});
  const owner = id => {
    const type = id >= 13n && id < types.length ? types[id] : null;
    return type?.kind === 5 && ([1, 3, 4].includes(type.array) || type.array === 2 && type.count < 0);
  };
  const ids = [-1n, 0n, 12n, ...types.keys().map(BigInt).filter(id => id >= 13n), BigInt(types.length), 2n ** 32n + 13n];
  const {p, bytes, readOnly} = programTables([], types, []);
  const destination = 3001;
  let count = 0;
  for (const type of ids) for (const elements of [0, 1]) {
    bytes.fill(0x9c, destination - 8, destination + 80);
    bytes.writeBigInt64LE(type, destination);
    bytes.writeUInt8(elements, destination + 24);
    readOnly(() => {
      for (const natural of ids) {
        const want = owner(natural) && types[natural].array === 1 && owner(type)
          && (elements === 1 || [2, 3, 4].includes(types[type].array));
        assert.equal(call(p, natural, destination), Number(want), `${natural} into ${type}`);
        count++;
      }
    });
  }
  return count;
}

const CASES = {
  life_isl_get_len: (name, call, {instance}) => boundedLength(name, call, instance),
  parse_rebase_index: rebasedIndex,
  wchk_decode_node: decodedNode,
  cg_inline_array_receiver: (name, call, {programTables}) => inlineReceiver(name, call, programTables),
};
export const narrowQueries = Object.keys(CASES);

export function narrowQuery(name, call, context) {
  console.log(name, "passed", CASES[name](name, call, context), "calls");
}
