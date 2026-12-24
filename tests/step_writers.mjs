// Run functions that are read one statement at a time against the same updates
// in JavaScript. The receipt says where fields, rows and free rows are, and
// every other byte of the page has to stay the same.
import assert from "node:assert/strict";

class Fault extends Error {}
function at(rows, i) {
  if (i < 0n || i >= BigInt(rows.length)) throw new Fault();
  return rows[Number(i)];
}
// Declared in selfhost/model.goose.
const TY_BOOL = 2n, TY_INT = 3n, TY_FLOAT = 4n, TF_UNSIGNED = 1n, F_BOUND_TYPE = 1n << 28n;
const N_INTEGER = 12n, N_FLOAT = 13n, N_BOOL = 15n, N_UNARY = 18n, T_MINUS = 22n;
const kind = (p, id) => id < 0n || id >= BigInt(p.types.length) ? 0n : p.types[Number(id)].kind;
// `(1 << n) - 1` with the shift count and the overflow of the machine.
const mask = n => BigInt.asIntN(64, (1n << (n & 63n)) - 1n);
const UPDATES = {
  opt_index_pool_path([p, bounds], expr, inclusive) {
    if (expr < 0n) return 0;
    const ty = at(p.nodes, expr).type_id;
    if (ty < 0n) return 0;
    const type = at(p.types, ty);
    if (type.kind !== TY_INT || type.index_type < 0n || type.pool < 0n) return 0;
    if (inclusive && (type.flags & F_BOUND_TYPE) !== 0n) return 0;
    const {component_owner: owner, component} = at(p.symbols, type.pool);
    bounds.path_sym = owner < 0n ? type.pool : owner;
    bounds.path_field = owner < 0n ? -1n : component;
    bounds.path_imm = 0n;
    return 1;
  },
  cg_const_divisor([p, out], id, rhs) {
    if (rhs < 0n || kind(p, id) !== TY_INT) return 0;
    const type = at(p.types, id);
    if (type.storage !== 0n || type.index_type >= 0n) return 0;
    const node = at(p.nodes, rhs), v = node.integer, bits = type.count;
    if (node.kind !== N_INTEGER || v === 0n) return 0;
    if ((type.flags & TF_UNSIGNED) !== 0n) {
      if (v < 0n && (bits < 64n || node.type_id !== id)) return 0;
      if (bits < 64n && v > mask(bits)) return 0;
    } else if (v < 0n || bits < 64n && v > mask(bits - 1n)) {
      return 0;
    }
    out.value = v;
    return 1;
  },
  cc_const_scalar_elem([p, out], node, mode) {
    let n = at(p.nodes, node);
    const neg = n.kind === N_UNARY && n.integer === T_MINUS && n.left >= 0n;
    if (neg) {
      if (mode === 1n && p.debug) return 0;
      n = at(p.nodes, n.left);
    }
    const ty = n.type_id < 0n ? 0n : kind(p, n.type_id);
    const word = BigInt.asUintN(64, n.integer);
    if (mode === 1n) {
      if (!(n.kind === N_INTEGER || !neg && n.kind === N_BOOL)) return 0;
      if (!(ty === TY_INT || !neg && ty === TY_BOOL)) return 0;
      out.value = BigInt.asIntN(64, neg ? -word : word);
      return 1;
    }
    if (n.kind !== N_FLOAT || ty !== TY_FLOAT || at(p.types, n.type_id).count !== 64n) return 0;
    // An infinity or a value that is not a number has no constant.
    if ((word >> 52n & 0x7ffn) === 0x7ffn) return 0;
    out.value = BigInt.asIntN(64, neg ? word ^ 1n << 63n : word);
    return 1;
  },
};
// Values that a table field often has, so that many calls get past the tests.
const COMMON = {
  cg_const_divisor: {
    kind: [TY_INT, N_INTEGER], storage: [0n], index_type: [-1n], count: [8n, 16n, 32n, 64n],
    integer: [-(1n << 63n), -1n, 0n, 1n, 127n, 128n, 255n, 256n, 65535n, 65536n,
      (1n << 31n) - 1n, 1n << 31n, (1n << 32n) - 1n, 1n << 32n],
  },
  cc_const_scalar_elem: {
    kind: [N_INTEGER, N_UNARY, N_UNARY, N_FLOAT, N_FLOAT, N_BOOL, TY_INT, TY_FLOAT, TY_BOOL], count: [64n, 64n, 32n],
    integer: [T_MINUS, T_MINUS, T_MINUS, 0n, 5n, -1n, -(1n << 63n), 0x3ff0n << 48n, 0x7ff0n << 48n,
      (0x7ff0n << 48n) - 1n, (0x7ff0n << 48n) + 1n, -(0x10n << 48n), -(0x10n << 48n) - 1n, (1n << 63n) - 1n],
  },
};
export const stepWriters = Object.keys(UPDATES);

function random(state) {
  return n => {
    state = BigInt.asUintN(64, state * 6364136223846793005n + 1442695040888963407n);
    return Number((state >> 33n) % BigInt(n));
  };
}

function store(bytes, type, pos, value) {
  if (type === 1 || type === 6) bytes.writeUInt8(Number(value), pos);
  else if (type === 4) bytes.writeInt32LE(Number(value), pos);
  else bytes.writeBigInt64LE(value, pos);
}

export function stepWriter(name, call, instance, {signature, wasm}) {
  const memory = Buffer.from(instance.exports.memory.buffer), pick = random(0x57e9n);
  const free = new Map(wasm.procedure.rows), {stack} = wasm.procedure;
  const records = [signature.projected, ...signature.projected.others ?? []];
  assert.equal(wasm.spare_bytes, 0, "no code buffer");
  const params = signature.parameters.slice(records.reduce((n, r) => n + r.observed.length, 0));
  const common = COMMON[name] ?? {};
  const value = (type, field) => {
    if (field in common && pick(8)) return common[field][pick(common[field].length)];
    if (type === 1) return BigInt(pick(2));
    if (type === 6) return BigInt(pick(256));
    if (pick(40)) return [-2n, -1n, -1n, 0n, 0n, 1n, 2n, 3n, 3n, 3n, 1n << 28n][pick(11)];
    const limit = 2n ** (type === 4 ? 31n : 63n);
    return [-limit, 1n - limit, limit - 2n, limit - 1n][pick(4)];
  };
  const behind = signature.written >= records.length;
  assert(!behind || signature.emission.written === records.length - 1, "only the last record stands apart");
  const counts = {returns: 0, faults: 0}, answers = new Set(), page = 16384, first = 8203;
  for (let run = 0; run < 20000; run++) {
    memory.fill(0xa7, first - 64, first + page);
    let next = first;
    const take = size => { const pos = next; next += size + 1 + pick(17); return pos; };
    const places = [], tables = [], bases = [], model = [];
    for (const {observed, bytes} of records) {
      const base = take(bytes), state = {};
      bases.push(base);
      model.push(state);
      for (const field of observed) {
        const pos = base + field.offset;
        if (!field.table) {
          // A borrowed number is a record with one field that has no name.
          const key = field.name || "value";
          state[key] = value(field.type, key);
          places.push(() => [[field.type, pos, state[key]]]);
          continue;
        }
        assert.equal(field.table.mode, "dynamic");
        const {stride, columns} = field.table, length = pick(5), spare = stride * (free.get(field.offset) ?? 0);
        const header = take(24), data = take(length * stride + spare + 16), pool = data + length * stride + spare;
        memory.writeUInt32LE(header, pos);
        memory.fill(0, header, header + 24);
        memory.writeUInt32LE(data, header);
        memory.writeUInt32LE(pool, header + 8);
        memory.fill(0, pool, pool + 16);
        memory.writeUInt32LE(data, pool + 8);
        const rows = state[field.name] =
          Array.from({length}, () => Object.fromEntries(columns.map(c => [c.name, value(c.type, c.name)])));
        tables.push(bytes => {
          bytes.writeUInt32LE(rows.length, header + 4);
          bytes.writeUInt32LE(data + rows.length * stride, pool);
        });
        places.push(() => rows.flatMap((row, i) => columns.map(c => [c.type, data + i * stride + c.offset, row[c.name]])));
      }
    }
    const frame = take(stack);
    assert(next < first + page && next < memory.length);
    if (stack) {
      // The scratch area ends exactly where the receipt lets it end.
      instance.exports.s.value = frame;
      instance.exports.l.value = frame + stack;
    }
    const write = bytes => {
      for (const table of tables) table(bytes);
      for (const cells of places) for (const [type, pos, v] of cells()) store(bytes, type, pos, v);
    };
    write(memory);
    const expected = Buffer.from(memory), args = params.map(type => value(type));
    let answer, fault = false;
    try {
      answer = UPDATES[name](model, ...args);
    } catch (error) {
      if (!(error instanceof Fault)) throw error;
      fault = true;
    }
    const passed = args.map((v, i) => params[i] === 5 ? v : Number(v));
    // The written record can stand behind other arguments.
    if (behind) passed.splice(signature.written - bases.length + 1, 0, bases.pop());
    const invoke = () => call(...bases, ...passed);
    if (fault) {
      assert.throws(invoke, /unreachable|unexpected import call/);
      counts.faults++;
      continue;
    }
    assert.equal(invoke(), answer, `${name}(${args})`);
    answers.add(answer);
    write(expected);
    expected.set(memory.subarray(frame, frame + stack), frame);
    assert.equal(Buffer.compare(memory, expected), 0, `${name}(${args}) left other memory`);
    if (stack) assert.equal(instance.exports.s.value, frame);
    counts.returns++;
  }
  assert(counts.returns >= 500 && answers.size > 1, `${name} returned only ${counts.returns} times`);
  console.log(name, "matched", counts);
}
