// Runtime cases of functions whose proofs are generated and that no other
// file of cases covers: two copies of counters, a key, a hash, a
// token position, a letter, two stacks and the code of a type. The expected answers
// are computed here from the source, not from the captured model.
import assert from "node:assert/strict";

const LOW = -(2n ** 63n), HIGH = 2n ** 63n - 1n;
const words = [LOW, LOW + 1n, -4294967297n, -2n, -1n, 0n, 1n, 2n, 77n, 4294967295n, 4294967296n, HIGH - 1n, HIGH];
const ints = [-2147483648, -78, -2, -1, 0, 1, 2, 77, 65536, 2147483647];
const u32 = x => BigInt.asUintN(32, BigInt(x));
const u64 = x => BigInt.asUintN(64, x);

const copied = {
  opt_mut_mark: {s0: 0, f0: 8, a0: 16, r0: 24, g0: 32, any0: 40},
  opt_mut_finish: {s0: 0, s1: 8, f0: 16, f1: 24, ad: 32, rd: 33, gd: 34, anyd: 35},
};
export const readyFunctions = [...Object.keys(copied), "life_leaf_hash", "diag_lower_byte", "check_effect_key",
  "wchk_decode_tok", "check_narrowed_add", "life_push_dep_root", "wchk_prim_code"];

function store(bytes, type, pos, value) {
  if (type === 1) bytes.writeUInt8(Number(value), pos);
  else if (type === 4) bytes.writeInt32LE(Number(value), pos);
  else bytes.writeBigInt64LE(BigInt(value), pos);
}

function counters(name, call, bytes, projected) {
  const at = 8203, mark = at + 401, dest = mark + 101;
  const sources = ["mut_slen", "mut_flen", "mut_arrays_gen", "mut_refs_gen", "mut_grow_gen", "mut_any_gen"];
  assert.deepEqual(projected.observed.map(f => f.name), sources);
  let calls = 0;
  for (let k = 0; k < 13 * 32; k++) {
    bytes.fill(0xa7, at - 32, dest + 96);
    const now = sources.map((_, i) => words[(k * (i + 1) + i) % words.length]);
    // Each counter is the marked one or another.
    const then = now.map((x, i) => (k >> (i % 5) & 1) === 0 ? x : words[(k + 3 * i) % words.length]);
    projected.observed.forEach((f, i) => store(bytes, 5, at + f.offset, now[i]));
    if (name === "opt_mut_finish") then.forEach((x, i) => store(bytes, 5, mark + 8 * i, x));
    const expected = Buffer.from(bytes);
    const changed = i => Number(now[i] !== then[i]);
    const want = name === "opt_mut_mark"
      ? {s0: now[0], f0: now[1], a0: now[2], r0: now[3], g0: now[4], any0: now[5]}
      : {s0: then[0], s1: now[0], f0: then[1], f1: now[1], ad: changed(2), rd: changed(3), gd: changed(4), anyd: changed(5)};
    for (const [field, offset] of Object.entries(copied[name])) {
      store(expected, typeof want[field] === "number" ? 1 : 5, dest + offset, want[field]);
    }
    assert.equal(name === "opt_mut_mark" ? call(at, dest) : call(at, mark, dest), dest);
    assert(bytes.equals(expected), `${name} case ${k}`);
    calls++;
  }
  return calls;
}

const finish = h => (h ^ h >> 29n) >> 1n;
function leaf(kind, node, v) {
  const pair = (high, low) => u32(high) << 32n | u32(low);
  const h = [
    [pair(kind, node), 11400714819323198485n],
    [pair(v.type_id, v.place), 14029467366897019727n],
    [pair(v.refs, v.contents), 1609587929392839161n],
    [pair(v.self_pools, v.relative_roots), 9650029242287828579n],
    [pair(v.tuple, v.element_array), 2870177450012600261n],
    [u32(v.reached) << 1n | BigInt(v.readonly), 12682985525061530331n],
  ].reduce((sum, [part, factor]) => sum ^ u64(part * factor), 0n);
  return finish(h);
}

function hashed(call, bytes, projected) {
  const at = 8203;
  let calls = 0;
  for (let k = 0; k < 640; k++) {
    bytes.fill(0xa7, at - 32, at + projected.bytes + 32);
    const v = {};
    projected.observed.forEach((f, i) => {
      v[f.name] = f.type === 1 ? k >> (i % 3) & 1 : ints[(k * (2 * i + 1) + (k >> 4) + i) % ints.length];
      store(bytes, f.type, at + f.offset, v[f.name]);
    });
    const before = Buffer.from(bytes);
    const a = words[k % words.length], b = words[(k * 5 + 2) % words.length];
    assert.equal(call(a, b, at), leaf(a, b, v));
    assert(bytes.equals(before));
    calls++;
  }
  return calls;
}

function position(call, bytes, projected) {
  const at = 8203, header = at + projected.bytes + 13, rows = header + 29;
  const [{offset, table: {stride, columns: [column]}}] = projected.observed;
  let calls = 0;
  for (const starts of [[], [0n], [5n, -9n, 1n << 40n, HIGH - 2147483647n]]) {
    bytes.fill(0xa7, at - 32, rows + 5 * stride);
    bytes.writeUInt32LE(header, at + offset);
    [rows, starts.length, starts.length, 0, 0, 0].forEach((x, i) => bytes.writeUInt32LE(x, header + 4 * i));
    starts.forEach((x, i) => store(bytes, 5, rows + i * stride + column.offset, x));
    const before = Buffer.from(bytes);
    for (const src of [-2147483648, -3, -2, -1, 0, 1, 2, 3, 4, 2147483647]) for (const off of ints) for (const base of words) {
      const start = src === -2 ? base : src < 0 ? undefined : starts[src];
      if (src >= starts.length) {
        assert.throws(() => call(at, src, off, base), /unreachable|unexpected import call/);
      } else {
        const want = start === undefined ? -1n : start + BigInt(off);
        // The entry condition leaves out a sum beyond 64 bits.
        if (want < LOW || want > HIGH) continue;
        assert.equal(call(at, src, off, base), want);
      }
      calls++;
    }
    assert(bytes.equals(before));
  }
  return calls;
}

// The code of a constant built-in type, or -1. The rows differ from a type
// with a code in one field at a time, and every flag bit is tried alone.
function primitive(call, bytes, projected) {
  const at = 8203, header = at + projected.bytes + 13, rows = header + 29;
  const [{offset, table: {stride, columns}}] = projected.observed;
  const good = {kind: 3n, count: 32n, flags: 4n, storage: 0n, pool: -1n, index_type: -1n};
  assert.deepEqual(columns.map(c => c.name).sort(), Object.keys(good).sort());
  const types = [];
  for (const kind of [...words, 3n, 4n, 5n]) for (const count of [0n, 7n, 8n, 9n, 16n, 32n, 33n, 64n, -1n, 4294967304n]) {
    for (const flags of [0n, 1n, 4n, 5n]) types.push({...good, kind, count, flags});
  }
  for (const kind of [2n, 3n, 4n]) {
    for (let bit = 0n; bit < 64n; bit++) for (const flags of [4n, 5n]) {
      types.push({...good, kind, flags: BigInt.asIntN(64, flags ^ 1n << bit)});
    }
    for (const field of ["storage", "pool", "index_type"]) for (const x of words) types.push({...good, kind, [field]: x});
  }
  const integer = {8: 0n, 16: 1n, 32: 2n};
  const code = t => {
    if ((t.flags & 4n) === 0n || (t.flags & ~5n) !== 0n || t.index_type >= 0n || t.storage !== 0n || t.pool >= 0n) return -1;
    if (t.kind === 2n) return 17;
    if (t.kind === 4n) return t.count === 32n ? 26 : 27;
    if (t.kind === 3n) return Number((t.flags & 1n ? 22n : 18n) + (integer[t.count] ?? 3n));
    return -1;
  };
  let calls = 0;
  const seen = new Set();
  for (const length of [0, 5, 12, 13, 14]) for (const type of types) {
    bytes.fill(0xa7, at - 32, rows + 15 * stride);
    bytes.writeUInt32LE(header, at + offset);
    [rows, length, length, 0, 0, 0].forEach((x, i) => bytes.writeUInt32LE(x, header + 4 * i));
    // The other rows hold a type with a different code.
    for (let i = 0; i < length; i++) for (const c of columns) {
      store(bytes, c.type, rows + i * stride + c.offset, (i === length - 1 ? type : {...good, kind: 2n})[c.name]);
    }
    const before = Buffer.from(bytes);
    for (const id of [LOW, -1n, 0n, 1n, 4n, 11n, 12n, 13n, 14n, 4294967308n, HIGH]) {
      const want = id < 0n || id >= BigInt(length) ? -1 : id < 12n ? Number(id)
        : code(id === BigInt(length - 1) ? type : {...good, kind: 2n});
      assert.equal(call(at, id), want, `type ${id} of ${length}`);
      seen.add(want);
      calls++;
    }
    assert(bytes.equals(before));
  }
  for (const want of [-1, 0, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) assert(seen.has(want), `code ${want}`);
  return calls;
}

// The rows of a growing array lie in a region. A record behind the region
// holds the end of the used part and the start of the rows.
function narrowed(call, bytes, projected) {
  const at = 8203, rows = at + projected.bytes + 29;
  const [list, count] = projected.observed;
  assert.deepEqual([list.name, count.name], ["narrowed_variables", "narrowed_count"]);
  let calls = 0, full = 0;
  for (const room of [0, 7, 8, 24]) for (let length = 0; length < 7; length++) for (let used = 0; used <= length; used++) for (const x of words) {
    bytes.fill(0xa7, at - 32, rows + 160);
    const end = rows + 8 * length, region = end + room, header = at + list.offset;
    [rows, length, region, 0, 0, 0].forEach((v, i) => bytes.writeUInt32LE(v, header + 4 * i));
    bytes.writeUInt32LE(end, region);
    bytes.writeUInt32LE(rows, region + 8);
    for (let i = 0; i < length; i++) store(bytes, 5, rows + 8 * i, 1000 + i);
    store(bytes, 5, at + count.offset, used);
    if (used === length && room < 8) {
      assert.throws(() => call(at, x), /unexpected import call abort/);
      full++;
      continue;
    }
    const expected = Buffer.from(bytes);
    if (used === length) {
      expected.writeUInt32LE(length + 1, header + 4);
      expected.writeUInt32LE(end + 8, region);
    }
    store(expected, 5, rows + 8 * used, x);
    store(expected, 5, at + count.offset, used + 1);
    call(at, x);
    assert(bytes.equals(expected), `${used} of ${length} used, room ${room}`);
    calls++;
  }
  assert(full > 0);
  return calls;
}

// The same layout. A root is pushed unless it is on top already, and a
// stack that is not above the floor always gets it.
function pushed(call, bytes, projected) {
  const at = 8203, rows = at + projected.bytes + 29;
  const field = name => projected.observed.find(f => f.name === name).offset;
  const header = at + field("dep_root_stack"), floor = at + field("dep_root_floor");
  let calls = 0, full = 0, kept = 0;
  for (const room of [0, 7, 8, 24]) for (let length = 0; length < 5; length++) for (const above of [-2, -1, 0, 1, 2]) for (const top of words) for (const x of [top, 5n, -1n]) {
    // With no rows and a floor below 0 the source reads row -1.
    if (length + above < 0 && length === 0) continue;
    bytes.fill(0xa7, at - 32, rows + 160);
    const end = rows + 8 * length, region = end + room;
    [rows, length, region, 0, 0, 0].forEach((v, i) => bytes.writeUInt32LE(v, header + 4 * i));
    bytes.writeUInt32LE(end, region);
    bytes.writeUInt32LE(rows, region + 8);
    for (let i = 0; i < length; i++) store(bytes, 5, rows + 8 * i, i + 1 === length ? top : x);
    store(bytes, 5, floor, length + above);
    const expected = Buffer.from(bytes);
    const grows = above >= 0 || top !== x;
    if (grows && room < 8) {
      assert.throws(() => call(at, x), /unexpected import call abort/);
      full++;
      continue;
    }
    if (grows) {
      expected.writeUInt32LE(length + 1, header + 4);
      expected.writeUInt32LE(end + 8, region);
      store(expected, 5, end, x);
    } else kept++;
    call(at, x);
    assert(bytes.equals(expected), `${x} on ${length} roots, floor ${length + above}`);
    calls++;
  }
  assert(full > 0 && kept > 0);
  return calls;
}

export function readyFunction(name, call, memory, signature) {
  const bytes = memory && Buffer.from(memory.buffer);
  let calls = 0;
  if (name in copied) calls = counters(name, call, bytes, signature.projected);
  else if (name === "life_leaf_hash") calls = hashed(call, bytes, signature.projected);
  else if (name === "wchk_decode_tok") calls = position(call, bytes, signature.projected);
  else if (name === "check_narrowed_add") calls = narrowed(call, bytes, signature.projected);
  else if (name === "life_push_dep_root") calls = pushed(call, bytes, signature.projected);
  else if (name === "wchk_prim_code") calls = primitive(call, bytes, signature.projected);
  else if (name === "diag_lower_byte") for (; calls < 256; calls++) {
    assert.equal(call(calls), calls >= 65 && calls <= 90 ? calls + 32 : calls);
  } else for (const node of words) for (const root of words) for (const kind of [...words, 14n, 15n, 16n]) {
    if (kind === HIGH) continue;
    // Outside the entry condition too, the shifts keep the low 64 bits.
    assert.equal(u64(call(node, root, kind)), u64(node << 34n) | u64(root << 4n) | u64(kind + 1n));
    calls++;
  }
  assert(calls > 0);
  console.log(name, "passed", calls, "calls");
}
