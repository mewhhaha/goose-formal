// Functions with loops, compared with their source on random tables. The
// capture lists where each field and column is.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const BLOCK = 11, NAME = 17, UNARY = 18, MEMBER = 21, INDEX = 22, SLICE = 23, IF = 27, LOOP = 30, MATCH = 31;
const TIMES = 23, TYPE_ARRAY = 5, TYPE_SLICE = 6, REF = 7, STRUCT = 8, ENUM = 9, TUPLE = 13;
const PAD = 524288, CONTEXT = 34359738368;

class Cycle extends Error {}

// Read a row as the emitted code does, which traps outside the table.
function at(rows, i) {
  if (i < 0 || i >= rows.length) throw new RangeError(`row ${i}`);
  return rows[i];
}

function limited() {
  let left = 5000;
  return () => { if (left-- === 0) throw new Cycle(); };
}

const kind = (types, i) => i < 0 || i >= types.length ? 0 : types[i].kind;
const downward = (table, column) => (t, x) => {
  for (let i = t[table].length - 1; i >= 0; i--) if (t[table][i][column] === x) return i;
  return -1;
};

function island(l, f, x, field) {
  const first = at(l[`isl.fn_${field}_first`], f).value, count = at(l[`isl.fn_${field}_count`], f).value;
  for (let i = 0; i < count; i++) if (at(l[`isl.fn_${field}_data`], first + i).value === x) return i;
  return -1;
}

function component({nodes, types}, id, x, byIndex) {
  const step = limited();
  let index = 0;
  for (let f = at(types, id).first; f >= 0; f = nodes[f].next) {
    step();
    const n = at(nodes, f);
    if (Math.floor(n.flags / PAD) % 2 === 0) {
      if ((byIndex ? index : f) === x) return byIndex ? n.type_id : index;
      index++;
    }
  }
  return -1;
}

// The type that a place expression names.
function place({nodes, types, symbols}, node) {
  const n = at(nodes, node);
  if (n.kind === NAME && n.symbol >= 0) return at(symbols, n.symbol).type_id;
  if (n.kind === MEMBER && n.symbol >= 0) return at(nodes, n.symbol).type_id;
  if (n.kind === INDEX) {
    const step = limited();
    let array = at(nodes, n.left).type_id;
    for (; kind(types, array) === REF; step()) array = types[array].element;
    if ([TYPE_ARRAY, TYPE_SLICE].includes(kind(types, array))) return types[array].element;
  }
  if (n.kind === UNARY && n.integer === TIMES) {
    const reference = at(nodes, n.left).type_id;
    if (kind(types, reference) === REF) return types[reference].element;
  }
  return n.type_id;
}

const placeColumns = {
  "nodes.kind": [NAME, MEMBER, INDEX, INDEX, INDEX, UNARY, BLOCK],
  "types.kind": [TYPE_ARRAY, TYPE_SLICE, REF, REF, REF, STRUCT],
  integer: [TIMES, TIMES, 1],
};

const nodeKinds = [IF, MATCH, BLOCK, LOOP, MEMBER, MEMBER, INDEX, SLICE, UNARY, UNARY, 17];
const typeKinds = [TYPE_SLICE, REF, STRUCT, STRUCT, STRUCT, TUPLE, TUPLE];

// Whether a value of the type can hold a view: the walk over the types
// that it contains, the known answers before it, and the kinds that need none.
function holdsScan({types, nodes}, type) {
  const step = limited(), work = [type];
  const add = x => { if (!work.includes(x)) work.push(x); };
  for (const type of work) {
    const t = at(types, type);
    if (t.kind === TYPE_SLICE || t.kind === REF && t.length_storage < 0) return true;
    if (t.kind === TYPE_ARRAY && t.element >= 0) add(t.element);
    if ([STRUCT, ENUM, TUPLE].includes(t.kind)) {
      for (let f = t.first; f >= 0; f = at(nodes, f).next) {
        step();
        if (at(nodes, f).type_id >= 0) add(nodes[f].type_id);
      }
    }
  }
  return false;
}

function holdsWalk(l, type) {
  if (type < 0) return false;
  const known = type < l.type_holds.length ? l.type_holds[type].value & 3 : 0;
  return known !== 0 ? known === 2 : holdsScan(l, type);
}

const heldKinds = {"types.kind": [TYPE_ARRAY, TYPE_ARRAY, STRUCT, STRUCT, ENUM, TUPLE, 1, 4, REF, TYPE_SLICE], length_storage: [0, 3, 3, -1]};
const heldAnswers = {...heldKinds, "type_holds.value": [0, 0, 4, 1, 2, 7]};

// What each function answers, written from its source, and the values that
// it tells apart in a column. Other columns get small numbers.
export const loopFunctions = {
  life_holds_scan: {list: true, columns: heldKinds, answer: holdsScan},
  life_holds_walk: {list: true, columns: heldAnswers, answer: holdsWalk},
  life_holds: {
    list: true,
    columns: heldAnswers,
    answer(l, type) {
      if (type < 0) return false;
      const t = at(l.types, type);
      if (t.kind === TYPE_SLICE) return true;
      if (t.kind === REF) return t.length_storage < 0;
      return [TYPE_ARRAY, STRUCT, ENUM, TUPLE].includes(t.kind) && holdsWalk(l, type);
    },
  },
  life_only_static: {
    columns: {first: [0, 1, 2, 3, 9], count: [0, 1, 2, 3], root: [0, 0, 0, 0, 0, 1]},
    answer({sets, alts}, set) {
      if (set === 0) return true;
      const {first, count} = at(sets, set);
      for (let i = 0; i < count; i++) if (at(alts, first + i).root !== 0) return false;
      return true;
    },
  },
  life_set_is_shallow_for: {
    columns: {first: [0, 1, 2, 3, 9], count: [0, 1, 2, 3], exact: [1, 1, 1, 0], class_parent: [-1, -1, -1, 2], class_base: [2, 9]},
    answer({roots, class_roots, sets, alts, frames}, frame, set) {
      if (set === 0) return true;
      const base = at(frames, frame).class_base, {first, count} = at(sets, set);
      for (let i = 0; i < count; i++) {
        const alt = at(alts, first + i), root = at(roots, alt.root);
        if (root.class_frame !== frame) continue;
        if (!alt.exact || at(class_roots, root.class_root).class_parent >= 0) return false;
        if (class_roots[root.class_root].class_index >= base) return false;
      }
      return true;
    },
  },
  life_depth_code: {
    answer({map_depths}, depths, count, depth) {
      if (depth <= 0) return 0;
      for (let i = 0; i < count; i++) if (at(map_depths, depths + i).value === depth) return 2 * (i + 1);
      return 0;
    },
  },
  life_isl_find_cal_slot: {answer: (l, f, x) => island(l, f, x, "cal")},
  life_isl_find_lsym_ord: {answer: (l, f, x) => island(l, f, x, "lsym")},
  coro_for_find: {answer: downward("coro.for_loops", "for_node")},
  coro_oneof_find: {answer: downward("coro.oneofs", "sym")},
  cg_sroa_field_index: {columns: {flags: [0, 1, PAD]}, answer: (p, id, x) => component(p, id, x, false)},
  cg_sroa_field_type: {columns: {flags: [0, 1, PAD]}, answer: (p, id, x) => component(p, id, x, true)},
  cg_frame_tail_type: {
    columns: {kind: typeKinds},
    answer({nodes, types}, id) {
      const step = limited();
      for (; kind(types, id) === STRUCT && types[id].tail >= 0; step()) id = at(nodes, types[id].tail).type_id;
      return id;
    },
  },
  cg_frame_prefix: {
    columns: {kind: typeKinds},
    answer({nodes, types}, id) {
      const step = limited();
      let sum = 0;
      for (; kind(types, id) === STRUCT && types[id].tail >= 0; step()) {
        const field = at(nodes, types[id].tail);
        sum += field.integer;
        id = field.type_id;
      }
      return sum;
    },
  },
  check_list_count: {
    answer({nodes}, n) {
      const step = limited();
      let count = 0;
      for (; n >= 0; n = at(nodes, n).next, count++) step();
      return count;
    },
  },
  validation_temporary_write: {
    columns: {"nodes.kind": nodeKinds, "types.kind": typeKinds, flags: [0, CONTEXT, CONTEXT + 3]},
    answer({nodes, types}, node, rebind) {
      const step = limited();
      for (let slot = rebind; node >= 0; slot = 0) {
        step();
        const n = at(nodes, node);
        if (n.type_id >= 0 && [REF, TYPE_SLICE].includes(at(types, n.type_id).kind) && !slot) return false;
        if ([IF, MATCH, BLOCK, LOOP].includes(n.kind)) return n.flags < CONTEXT;
        if (![MEMBER, INDEX, SLICE, UNARY].includes(n.kind)) return false;
        node = n.left;
      }
      return false;
    },
  },
  cc_ordinal_type: {
    columns: {kind: typeKinds},
    answer({nodes, types}, id, ordinal) {
      if (kind(types, id) !== TUPLE) return id;
      let field = types[id].first;
      for (let i = 0; i < ordinal; i++) if (field >= 0) field = at(nodes, field).next;
      return field < 0 ? -1 : at(nodes, field).type_id;
    },
  },
  cc_dispatch_parameter: {
    answer({nodes, types, symbols}, arm, ordinal) {
      let field = at(types, at(symbols, at(nodes, arm).symbol).type_id).first;
      for (let i = 0; i < ordinal; i++) field = at(nodes, field).next;
      return field;
    },
  },
  cc_place_type: {columns: placeColumns, answer: place},
  ws_callees_subset: {answer: (_, a, b) => a.every(x => b.includes(x))},
};

// A function with a growing local array takes a free channel of the data stack.
// Put the inputs behind that channel. A call may write only to the channel and
// to its own frame, and it has to give the channel back.
function channelOnly({memory, a, s, n: channels, e: edges}, scratch) {
  const edge = i => new DataView(memory.buffer).getUint32(edges.value + 4 * i, true);
  const free = channels.value, [low, high] = [edge(free), edge(free + 1)], frame = s.value;
  memory.grow(Math.max(0, Math.ceil(high / 65536) - memory.buffer.byteLength / 65536) + 2);
  return run => {
    const {buffer} = memory, before = Buffer.from(Buffer.from(buffer));
    run();
    const after = Buffer.from(buffer);
    assert.equal(memory.buffer, buffer);
    for (const [start, end] of [[0, frame], [frame + scratch, low], [high, after.length]]) {
      assert(before.subarray(start, end).equals(after.subarray(start, end)));
    }
    assert.deepEqual([a.value, s.value, channels.value], [0, frame, free]);
  };
}

export function loopFunction(name, call, programTables, exports, folder, scratch) {
  const {memory, a} = exports;
  const {answer, columns = {}, list} = loopFunctions[name];
  const {projected, params, integer_slices: slices = []} =
    JSON.parse(readFileSync(join(folder, "capture.json"), "utf8")).functions[0];
  let seed = 11, faults = 0, cycles = 0;
  const seen = new Map();
  const alone = list && channelOnly(exports, scratch);
  const globals = [a, exports.s, exports.n].filter(x => x).map(x => [x, x.value]);
  const below = n => (seed = seed * 48271 % 2147483647) % n;
  const link = () => below(4) === 0 ? -1 : below(50) === 0 ? [6, -7, 2 ** 31 - 1][below(3)] : below(6);

  function compare(tables, args, record) {
    let expected;
    try {
      expected = Number(answer(tables, ...args));
    } catch (error) {
      if (error instanceof Cycle) { cycles++; return; } // the compiled loop goes around too
      assert(error instanceof RangeError, error);
      assert.throws(() => call(...record), /unreachable|unexpected import call/, `${args}`);
      for (const [global, value] of globals) global.value = value;
      faults++;
      return;
    }
    assert.equal(Number(call(...record)), expected, `${args} ${JSON.stringify(tables)}`);
    seen.set(expected, 1 + (seen.get(expected) ?? 0));
  }

  for (let round = 0; round < 1500; round++) {
    if (slices.length) {
      const bytes = Buffer.from(memory.buffer);
      const lists = params.map(() => Array.from({length: below(5)}, () => below(4) - 1));
      let start = bytes.length;
      const packed = lists.map(list => {
        start -= 4 * list.length;
        list.forEach((x, i) => bytes.writeInt32LE(x, start + 4 * i));
        return BigInt(list.length) << 32n | BigInt(start);
      });
      compare({}, lists, packed);
      continue;
    }
    const {p, bytes, rows, readOnly} = programTables([], [], []);
    const inner = 6001; // the record behind a stored reference
    const tables = {};
    for (const {name: field, offset, reference, table} of projected.observed) {
      const values = Array.from({length: below(12) ? 6 : below(3)}, () => Object.fromEntries(table.columns.map(({name: column}) => {
        const choice = columns[`${field}.${column}`] ?? columns[column];
        return [column, choice ? choice[below(choice.length)] : link()];
      })));
      if (reference) bytes.writeUInt32LE(inner, p + reference.offset);
      tables[field] = values;
      rows(offset, table.mode === "dynamic" ? 1053 + 40 * Object.keys(tables).length : null, table.stride, values,
           table.columns.map(({name: column, offset: place, type}) => [column, place, {1: 8, 4: 32, 5: 64}[type]]), reference ? inner : p);
    }
    (alone || readOnly)(() => {
      for (let i = 0; i < 6; i++) {
        const args = params.slice(1).map(type => type === 1 ? below(2) : below(9) - 1);
        compare(tables, args, [p, ...args.map((x, k) => params[k + 1] === 1 ? x : BigInt(x))]);
      }
    });
  }
  // The random tables have to reach different answers and, except for a
  // search that is always in range, a read outside a table.
  assert(seen.size > 1 && [...seen.values()].reduce((x, y) => x + y) > 500, `${name}: ${[...seen]}`);
  assert(faults > 20 || name.startsWith("coro_") || slices.length, `${name}: ${faults} faults`);
  console.log(name, [...seen.values()].reduce((x, y) => x + y), "answers of", seen.size, "kinds,", faults, "traps and", cycles, "cycles left out");
}
