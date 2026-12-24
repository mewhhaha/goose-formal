// Run functions that update one record against the same updates in
// JavaScript. The receipt says where the fields and rows are, and every
// other byte of the page has to stay the same.
import assert from "node:assert/strict";

const LOW = -(2n ** 63n), HIGH = 2n ** 63n - 1n;
const BITS = {4: 32n, 5: 64n};

// A sum that overflows is outside the entry condition.
class Outside extends Error {}
function add(a, b) {
  const sum = a + b;
  if (sum < LOW || sum > HIGH) throw new Outside();
  return sum;
}

// A read or write of a row that isn't there traps in the source.
class Fault extends Error {}
function at(rows, i) {
  if (i < 0n || i >= BigInt(rows.length)) throw new Fault();
  return rows[Number(i)];
}

const less = (o, key) => { o[key] = add(o[key], -1n); };

const UPDATES = {
  life_pop_holds(l, target) {
    while (l.hold_count > target) {
      less(l, "hold_count");
      const k = at(l.holds, l.hold_count).kind;
      if (k === 1n || k === 2n) {
        less(l, "build_holds");
        if (k === 2n) less(l, "construct_holds");
      } else if (k === 7n) less(l, "format_holds");
    }
  },
  // The functions of examples/loop_writers.
  drain(s, end) {
    while (s.used > end) {
      less(s, "used");
      const k = at(s.rows, s.used).kind;
      if (k === 3n) less(s, "open");
      else if (k === 4n) s.seen = 1n;
    }
  },
  latest(s, kind) {
    s.rows.forEach((row, i) => { if (row.kind === kind) Object.assign(s, {last: BigInt(i), seen: 1n}); });
  },
  first(s, kind) {
    s.open = 0n;
    const i = s.rows.findIndex(row => row.kind === kind);
    if (i >= 0) s.last = BigInt(i);
    else s.seen = 0n;
  },
  reset(s) { Object.assign(s, {last: 0n, seen: 0n}); },
  unwind(s, kind) {
    if (kind === 0n) return UPDATES.reset(s);
    s.last = 5n;
    while (s.used > 0n) {
      less(s, "used");
      if (at(s.rows, s.used).kind === kind) less(s, "last");
    }
  },
};
export const recordWriters = Object.keys(UPDATES);

function random(seed) {
  let state = seed;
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

export function recordWriter(name, call, instance, signature) {
  const memory = Buffer.from(instance.exports.memory.buffer);
  const {observed, bytes: size} = signature.projected;
  // The record stands for its observed fields in the list of parameters.
  const params = signature.parameters.slice(observed.length);
  const pick = random(0x5eedn);
  // Mostly numbers that can also be indices of the few rows.
  const small = [-2n, -1n, -1n, 0n, 0n, 0n, 1n, 1n, 2n, 3n, 4n, 5n, 7n];
  const value = type => {
    if (type === 1) return BigInt(pick(2));
    if (type === 6) return BigInt(pick(256));
    if (pick(40)) return small[pick(small.length)];
    const limit = 2n ** (BITS[type] - 1n);
    return [-limit, 1n - limit, limit - 2n, limit - 1n][pick(4)];
  };
  const record = 8203, tables = record + size + 61;
  const counts = {returns: 0, faults: 0, outside: 0};
  const changed = new Set();
  for (let run = 0; run < 20000; run++) {
    // Neighbours of the record and of every row hold a pattern.
    let next = tables;
    memory.fill(0xa7, record - 64, tables + 9000);
    const model = {}, places = [];
    for (const field of observed) {
      const pos = record + field.offset;
      if (!field.table) {
        model[field.name] = value(field.type);
        places.push([field.type, pos, () => model[field.name], field.name]);
        continue;
      }
      const {mode, stride, columns} = field.table, rows = pick(5);
      let header = pos;
      if (mode === "dynamic") {
        memory.writeUInt32LE(next, pos);
        header = next;
        next += 24 + 7;
      }
      memory.writeUInt32LE(next, header);
      memory.writeUInt32LE(rows, header + 4);
      memory.writeUInt32LE(rows, header + 8);
      memory.fill(0, header + 12, header + 20);
      model[field.name] = Array.from({length: rows}, (_, i) => {
        const row = {};
        for (const column of columns) {
          row[column.name] = value(column.type);
          places.push([column.type, next + i * stride + column.offset, () => row[column.name],
            `${field.name}.${column.name}`]);
        }
        return row;
      });
      next += rows * stride + 13;
    }
    assert(next < tables + 9000 && next < memory.length);
    for (const [type, pos, read] of places) store(memory, type, pos, read());
    const before = Buffer.from(memory), old = places.map(([, , read]) => read());
    const args = params.map(value);
    let answer, fault = false;
    try {
      answer = UPDATES[name](model, ...args);
    } catch (error) {
      if (error instanceof Outside) { counts.outside++; continue; }
      if (!(error instanceof Fault)) throw error;
      fault = true;
    }
    const invoke = () => call(record, ...args.map((v, i) => params[i] === 5 ? v : Number(v)));
    if (fault) {
      assert.throws(invoke, /unreachable|unexpected import call/);
      counts.faults++;
      continue;
    }
    assert.equal(invoke(), answer, `${name}(${args})`);
    places.forEach(([type, pos, read, label], i) => {
      store(before, type, pos, read());
      if (read() !== old[i]) changed.add(label);
    });
    assert.equal(Buffer.compare(memory, before), 0, `${name}(${args}) left other memory`);
    counts.returns++;
  }
  assert(counts.returns >= 500, `${name} returned only ${counts.returns} times`);
  console.log(name, "matched", counts, "and changed", [...changed].sort().join(", "));
}
