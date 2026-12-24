// Compare compiled queries on narrow integers, opcodes and an array receiver.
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
    // The least i32 has no negation.
    if (code === LOW) continue;
    const want = code === -1n ? -1n : code >= 0n ? mod + code : synth - code - 2n;
    if (!fits(want)) continue;
    assert.equal(BigInt(call(Number(code), mod, synth)), want);
    count++;
  }
  return count;
}

function decodedScope(name, call) {
  let count = 0;
  const bases = [...ends, LOW * 2n, HIGH * 2n];
  for (const code of ends) for (const scope of bases) for (const base of bases) {
    // The least i32 has no negation.
    if (code === LOW) continue;
    const want = code === -1n ? -1n : code === -2n ? scope : code >= 0n ? code : base - code - 3n;
    if (!fits(want)) continue;
    assert.equal(BigInt(call(Number(code), scope, base)), want);
    count++;
  }
  return count;
}

// Opcodes from the Wasm specification: i32, i64, f32, f64. A second
// entry is the unsigned form.
const TOKENS = {PLUS: 21n, MINUS: 22n, MUL: 23n, DIV: 24n, MOD: 25n, BITAND: 49n, BITOR: 50n, XOR: 51n, SHL: 43n, SHR: 44n, EQ: 37n, DOTEQ: 19n, NEQ: 38n, DOTNEQ: 20n, LT: 39n, GT: 40n, LTEQ: 41n, GTEQ: 42n};
const OPCODES = {
  PLUS: [[0x6a], [0x7c], 0x92, 0xa0], MINUS: [[0x6b], [0x7d], 0x93, 0xa1], MUL: [[0x6c], [0x7e], 0x94, 0xa2],
  DIV: [[0x6d, 0x6e], [0x7f, 0x80], 0x95, 0xa3], MOD: [[0x6f, 0x70], [0x81, 0x82]],
  BITAND: [[0x71], [0x83]], BITOR: [[0x72], [0x84]], XOR: [[0x73], [0x85]],
  SHL: [[0x74], [0x86]], SHR: [[0x75, 0x76], [0x87, 0x88]],
  EQ: [[0x46], [0x51], 0x5b, 0x61], NEQ: [[0x47], [0x52], 0x5c, 0x62], DOTEQ: [[0x46], [0x51]], DOTNEQ: [[0x47], [0x52]],
  LT: [[0x48, 0x49], [0x53, 0x54], 0x5d, 0x63], GT: [[0x4a, 0x4b], [0x55, 0x56], 0x5e, 0x64],
  LTEQ: [[0x4c, 0x4d], [0x57, 0x58], 0x5f, 0x65], GTEQ: [[0x4e, 0x4f], [0x59, 0x5a], 0x60, 0x66],
};

function numericOpcode(name, call) {
  const rows = new Map(Object.entries(TOKENS).map(([key, token]) => [token, OPCODES[key]]));
  let count = 0;
  for (let op = -1n; op <= 64n; op++) for (const [column, type] of [0x7fn, 0x7en, 0x7dn, 0x7cn].entries()) {
    for (const unsigned of [0, 1]) {
      const entry = rows.get(op)?.[column] ?? 0;
      const want = Array.isArray(entry) ? entry[unsigned] ?? entry[0] : entry;
      assert.equal(call(op, type, unsigned), BigInt(want), `operator ${op} at ${type}`);
      count++;
    }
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
  wchk_decode_scope: decodedScope,
  cg_numeric_opcode: numericOpcode,
  cg_inline_array_receiver: (name, call, {programTables}) => inlineReceiver(name, call, programTables),
};
export const narrowQueries = Object.keys(CASES);

export function narrowQuery(name, call, context) {
  console.log(name, "passed", CASES[name](name, call, context), "calls");
}
