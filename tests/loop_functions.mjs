// Functions with loops and other reads, compared with their source on random tables. The
// capture lists where each field and column is.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const PARAM = 4, READ = 10, BLOCK = 11, NAME = 17, UNARY = 18, MEMBER = 21, INDEX = 22, SLICE = 23, IF = 27, LOOP = 30, MATCH = 31, ASSIGN = 36, CALL = 20, FUNCTION_VALUE = 43;
const S_FUNCTION = 1, S_BUILTIN = 64;
const VOID = 1, I32 = 4, I64 = 5, TIMES = 23, INT = 3, TYPE_ARRAY = 5, TYPE_SLICE = 6, REF = 7, STRUCT = 8, ENUM = 9, TUPLE = 13;
const FUNCTION = 10, OWNING = [1, 3, 4], MUTABLE = 8;
const PAD = 524288, CHECKFREE = 1048576, CONTEXT = 34359738368, HIDDEN = 2 ** 55, TYPE_U16 = 7, TEXT = 12, SHORT_TEXT = 8001, EXTRA = 2 ** 47, TRUSTED = 2 ** 49, VARIABLE = 2 ** 31;

class Cycle extends Error {}

// Read a row as the emitted code does, which traps outside the table.
function at(rows, i) {
  if (i < 0 || i >= rows.length) throw new RangeError(`row ${i}`);
  return rows[i];
}

// A result as an unsigned 64-bit number.
const text64 = x => String(BigInt.asUintN(64, BigInt(x)));

function limited() {
  let left = 5000;
  return () => { if (left-- === 0) throw new Cycle(); };
}

// The slot of a symbol, or the free one where a search for it ends.
const SYMBOLS = [-1, -1, 0, 1, 2, 3, 4, 5, 6];
function slot(slots, symbol) {
  const step = limited(), mask = slots.length - 1;
  let i = symbol & mask;
  for (; at(slots, i).symbol >= 0 && slots[i].symbol !== symbol; i = i + 1 & mask) step();
  return i;
}

function slotAt({slot_base, slots}, symbol) {
  if (slot_base < 0) return slot(slots, symbol);
  const index = symbol - slot_base;
  return index >= 0 && index < slots.length - 1 ? index : slots.length - 1;
}

function localIndex(symbol, slot_base, slots, result, kind = INT, count = 64) {
  return {
    args: [null, 0], result,
    tables: {
      nodes: [{kind: NAME, type_id: 0, symbol}], types: [{kind, count}], slot_base,
      slots: slots.map(([symbol, local, value]) => ({symbol, local, value})),
    },
  };
}

function hoistCase(nodes, rows, result, expr = 0) {
  return {args: [null, expr], result, tables: {nodes, hoists: rows.map(([sym, field]) => ({sym, field}))}};
}

function unwrap(nodes, expr) {
  const step = limited();
  while (expr >= 0) {
    const node = at(nodes, expr);
    if (node.kind !== UNARY || node.integer !== TIMES) return node;
    step();
    expr = node.left;
  }
}

const SLOTS = [-1, -1, 0, 1, 2, 3, 4, 5, 6];
const word = x => BigInt.asUintN(64, x), mixed = h => h ^ h >> 29n;
const signed64 = x => Number(BigInt.asIntN(64, x));

// Follow the slots of a table from a hash until `found` gives an answer.
function probe(hash, mask, found) {
  const step = limited();
  for (let i = signed64(hash & word(BigInt(mask)));; i = i + 1 & mask) {
    const answer = found(i);
    if (answer !== undefined) return answer;
    step();
  }
}

// What a node keeps outside of its row: a direct index, or a search from its hash.
const extraColumns = {
  flags: [0, 1, EXTRA, EXTRA, EXTRA, EXTRA + 1], node: [0, 1, 2, 3, 4, 5],
  "node_extra_direct.value": [0, 0, 1, 2, 3, 7], "node_extra_slots.value": [0, 1, 2, 3, 4, 5, 6],
};
function extra(tables, id, field) {
  return Math.floor(at(tables.nodes, id).flags / EXTRA) % 2 === 0 ? -1 : extraEntry(tables, id, field);
}
function extraEntry({node_extra_direct, node_extra_slots, node_extras}, id, field) {
  const direct = id >= 0 && id < node_extra_direct.length ? node_extra_direct[id].value : 0;
  if (direct !== 0) return at(node_extras, direct - 1)[field];
  const hash = word(BigInt(id) * 11400714819323198485n);
  return probe(hash ^ hash >> 32n, node_extra_slots.length - 1, i => {
    const entry = at(node_extra_slots, i).value;
    return entry === 0 || at(node_extras, entry - 1).node === id ? at(node_extras, entry - 1)[field] : undefined;
  });
}
// A size that does not fit into a node stands beside it.
const WIDE_AUX = -(2 ** 31);
const layoutAux = (tables, id, aux) => aux === WIDE_AUX ? extraEntry(tables, id, "wide_aux") : aux;
const extraField = field => ({columns: extraColumns, answer: (tables, id) => extra(tables, id, field)});

// A declaration and the ones it was copied from, up to the last of the same kind.
const queueDeclaration = {
  columns: {...extraColumns, kind: [0, 0, 0, 1], origin: [-1, -1, 0, 1, 2, 3, 4]},
  answer(tables, declaration) {
    const step = limited(), kind = id => at(tables.nodes, id).kind;
    let node = declaration;
    for (let next; node >= 0 && (next = extra(tables, node, "origin")) >= 0 && kind(next) === kind(node); node = next) step();
    return node;
  },
};

const fromLibrary = (tokens, sources, token) =>
  token >= 0 && token < tokens.length ? at(sources, tokens[token].source).library : 0;

// Generic, default, property, format-raw, thread, extern, checkfree, synthetic.
const excludedWatchFlags = [128, 2 ** 24, 2 ** 39, 2 ** 38, 2 ** 16, 8, CHECKFREE, 2 ** 34];

const kind = (types, i) => i < 0 || i >= types.length ? 0 : types[i].kind;
function* parts(nodes, types, id) {
  const step = limited();
  for (let part = id < -1 ? -2 - id : types[id].first; part >= 0; part = at(nodes, part).next) {
    step();
    yield part;
  }
}
const downward = (table, column) => (t, x) => {
  for (let i = t[table].length - 1; i >= 0; i--) if (t[table][i][column] === x) return i;
  return -1;
};

function island(l, f, x, field) {
  const first = at(l[`isl.fn_${field}_first`], f).value, count = at(l[`isl.fn_${field}_count`], f).value;
  for (let i = 0; i < count; i++) if (at(l[`isl.fn_${field}_data`], first + i).value === x) return i;
  return -1;
}

const typeColumns = {
  "types.kind": [INT, TYPE_ARRAY, REF, STRUCT, ENUM, FUNCTION], array_kind: [0, 1, 2, 3, 4], count: [-1, 0, 3],
  size: [0, 1, 8, 40], storage: [0, 1, 2], length_storage: [-1, 0, 1],
};
// The bytes of a type on a machine with 32-bit addresses. The first 13 types are built in.
function typeSize({types}, id) {
  if (id < 0 || id >= types.length) return 0;
  const {kind, array_kind, count, size, storage} = types[id];
  if (id >= 13 && kind === TYPE_ARRAY && (OWNING.includes(array_kind) || array_kind === 2 && count < 0)) return 24;
  if (kind === INT && storage === 1 || kind === FUNCTION) return 8;
  return id >= 13 && [TYPE_ARRAY, STRUCT, ENUM].includes(kind) && size === 0 ? 1 : size;
}
// The fields of a record, whose padding is a field without a type.
const layoutColumns = {
  ...extraColumns, ...typeColumns, flags: [0, 0, 1, PAD, PAD + 1], first: [-1, 0, 1, 2, 3], next: [-1, -1, 0, 1, 2, 3, 4, 5],
  aux: [0, 1, 7, WIDE_AUX], type_id: [-1, 0, 1, 12, 13, 14, 15], tail: [-1, 0, 1, 2, 3], wide_aux: [-1, 5, 2 ** 40],
};
function layoutSum(tables, id, stop, size) {
  const step = limited();
  let bytes = 0;
  for (let f = at(tables.types, id).first; f >= 0 && f !== stop; f = tables.nodes[f].next) {
    step();
    const {flags, aux, type_id} = at(tables.nodes, f);
    bytes += Math.floor(flags / PAD) % 2 ? layoutAux(tables, f, aux) : size(type_id);
  }
  return bytes;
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

function keyHash(_, th0, th1, keys, first, count) {
  let h = mixed(word(th0 * 11400714819323198485n) ^ word(th1 * 14029467366897019727n) ^ word(BigInt(count) * 1609587929392839161n));
  for (let i = 0; i < count; i++) h = mixed(word((h ^ word(BigInt(at(keys, first + i)))) * 1099511628211n));
  return h || 1n;
}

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
// A root among the alternatives of a set, which a short set keeps in any order.
function findRoot(sets, alts, set, root) {
  const {first, count} = at(sets, set);
  if (count < 8) {
    for (let i = first; i < first + count; i++) if (at(alts, i).root === root) return i;
    return -1;
  }
  for (let low = first, high = first + count; low < high;) {
    const middle = low + Math.floor((high - low) / 2), found = at(alts, middle).root;
    if (found === root) return middle;
    if (found < root) low = middle + 1; else high = middle;
  }
  return -1;
}

export const loopFunctions = {
  life_holds_scan: {list: true, columns: heldKinds, answer: holdsScan},
  life_holds_walk: {list: true, columns: heldAnswers, answer: holdsWalk},
  life_cycle_destination: {
    columns: {
      "nodes.kind": [ASSIGN, ASSIGN, ASSIGN, NAME, MEMBER, INDEX, SLICE, UNARY, BLOCK],
      "types.kind": [TYPE_ARRAY, TYPE_SLICE, REF, REF, STRUCT],
      class_parent: [-1, -1, -1, 1], class_base: [1, 2, 5, 6],
    },
    examples: [STRUCT, TYPE_ARRAY, TYPE_SLICE].flatMap(element => [[], [MEMBER, INDEX, SLICE, UNARY]].map(chain => ({
      args: [null, 0, null, 0], result: element === STRUCT,
      tables: {
        root: 0, from: -1, exact: 1, slotread: 1,
        roots: [{class_root: 0, class_frame: 0}], class_roots: [{class_index: 0, class_parent: -1}],
        frames: [{class_base: 1}], symbols: [{type_id: 0}],
        types: [{kind: REF, element: 1}, {kind: element, element: -1}],
        nodes: [ASSIGN, ...chain, NAME].map((kind, i) => ({kind, left: i + 1, symbol: 0})),
      },
    }))),
    answer({nodes, types, symbols}, {roots, class_roots, frames}, node, dest, path) {
      if (node < 0 || at(nodes, node).kind !== ASSIGN || path < 0 || at(types, path).kind === TYPE_ARRAY) return false;
      const root = at(roots, dest.root);
      if (!dest.exact || dest.from >= 0) return true;
      const owner = at(class_roots, root.class_root);
      if (owner.class_parent >= 0) return true;
      if (root.class_frame < 0) return false;
      if (owner.class_index >= at(frames, root.class_frame).class_base) return true;
      if (!dest.slotread) return false;
      const seen = new Set();
      for (let i = nodes[node].left; i >= 0; i = nodes[i].left) {
        if (seen.has(i)) throw new Cycle();
        seen.add(i);
        const n = at(nodes, i);
        if (n.kind === NAME) {
          if (n.symbol < 0) return false;
          const ty = at(symbols, n.symbol).type_id;
          return ty >= 0 && at(types, ty).kind === REF &&
            ![TYPE_ARRAY, TYPE_SLICE].includes(at(types, types[ty].element).kind);
        }
        if (![MEMBER, INDEX, SLICE, UNARY].includes(n.kind)) return false;
      }
      return false;
    },
  },
  cg_capture_pair_slot: {
    columns: {"capture_pair_slots.value": [-1, 0, 0, 1, 2, 3, 4, 5, 6, 8]},
    signed: true,
    // Hit, wraparound, mismatch in the first component, negative sentinel and large products.
    examples: [
      [[[1, 0]], [1, 1, 1, 1], [1, 0], 3],
      [[[1, 1], [1, 0]], [2, 0, 0, 1], [1, 0], 0],
      [[[0, 2], [1, 2]], [2, 1, 2, 2], [1, 2], 2],
      [[], [8, -1, 8, 8], [-1, 0], 1],
      [[], [0, 0, 0, 0, 0, 0], [9223344366821, 549742608701], 0],
    ].map(([items, slots, args, result]) => ({
      tables: {
        captures: items.map(([fn, symbol]) => ({function: fn, symbol})),
        capture_pair_slots: slots.map(value => ({value})),
      },
      args, result,
    })),
    answer({captures, capture_pair_slots: slots}, fn, symbol) {
      const mask = BigInt(slots.length - 1);
      const seen = new Set();
      let slot = Number(((BigInt(fn) * 1000003n) ^ (BigInt(symbol) * 16777619n)) & mask);
      while (at(slots, slot).value > 0) {
        if (seen.has(slot)) throw new Cycle();
        seen.add(slot);
        const item = at(captures, slots[slot].value - 1);
        if (item.function === fn && item.symbol === symbol) break;
        slot = Number(BigInt(slot + 1) & mask);
      }
      return slot;
    },
  },
  life_class_frame: {
    columns: {key_hash: [-1, 0, 0, 1, 2, 3, 5], key_len: [0, 1, 2, 3, 4], value: [-1, 0, 0, 1, 2, 4]},
    answer({frames, class_heads: heads, class_keys: keys, key_scratch: scratch}, {hash, key_len: length}) {
      if (!heads.length) return -1;
      const seen = new Set();
      let index = heads[Number(BigInt(hash) & BigInt(heads.length - 1))].value;
      while (index >= 0) {
        if (seen.has(index)) throw new Cycle();
        seen.add(index);
        const frame = at(frames, index);
        if (frame.key_hash === hash && frame.key_len === length) {
          let same = true;
          for (let item = 0; item < length; item++) {
            if (at(keys, frame.key + item).value !== at(scratch, item).value) { same = false; break; }
          }
          if (same) return index;
        }
        index = frame.next_class;
      }
      return -1;
    },
  },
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
  validation_c_nested_ref: {
    list: true,
    columns: {"nodes.kind": [38, 38, 40, 40, 9, 17], "types.kind": [REF, REF, 4], symbol: [0, 1, 2, -1]},
    answer({nodes, types, symbols}, syntax) {
      const seen = new Set();
      for (let current = syntax; current >= 0;) {
        if (seen.has(current)) return false;
        seen.add(current);
        const n = at(nodes, current);
        if (n.kind === 40) {
          if (n.left < 0) return false;
          const type = at(nodes, n.left).type_id;
          return type >= 0 && at(types, type).kind === REF;
        }
        if (n.kind !== 38 || n.symbol < 0) return false;
        const decl = at(symbols, n.symbol).node;
        if (decl < 0 || at(nodes, decl).kind !== 9) return false;
        current = nodes[decl].left;
      }
      return false;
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
  cc_param_symbol: {
    answer({nodes}, fn, index) {
      const step = limited();
      let position = 0;
      for (let f = at(nodes, fn).first; f >= 0; f = at(nodes, f).next, position++) {
        step();
        if (position === index) return at(nodes, f).symbol;
      }
      return -1;
    },
  },
  cc_place_type: {columns: placeColumns, answer: place},
  cc_queue_type: {
    columns: {"nodes.kind": [CALL, CALL, CALL, NAME], "types.kind": [REF, REF, STRUCT, ENUM],
              flags: [0, S_BUILTIN, S_BUILTIN | S_FUNCTION], index: [9, 10, 10, 10, 11, 12, 13, 14]},
    answer({nodes, symbols, types}, node) {
      const n = at(nodes, node);
      if (n.kind !== CALL || n.symbol < 0) return -1;
      const {flags, index} = at(symbols, n.symbol);
      if (!(flags & S_BUILTIN) || index < 10 || index > 13) return -1;
      if (index === 10) {
        if (n.first < 0) return -1;
        const step = limited();
        let type = at(nodes, n.first).type_id;
        while (type >= 0 && at(types, type).kind === REF) {
          step();
          type = types[type].element;
        }
        return type;
      }
      const first = n.left < 0 ? -1 : at(nodes, n.left).first;
      return first < 0 ? -1 : at(nodes, first).type_id;
    },
  },
  cache_is_hex64: {
    text: {lengths: [64, 64, 64, 63, 65, 0], usual: "0123456789abcdef09af", other: "/:`gAF\0\x80\xff"},
    answer: (_, text) => text.length === 64 && /^[0-9a-f]*$/.test(String.fromCharCode(...text)),
  },
  life_canon: {
    answer: ({"ro.type_canon": canon}, type) => type < 0 || type >= canon.length ? type : canon[type].value,
    total: true,
  },
  life_in_scope: {
    answer({"ro.scope_ranges": ranges}, scope, parent) {
      if (parent < 0 || scope < parent) return 0;
      if (scope === parent) return 1;
      const point = at(ranges, scope).first, range = at(ranges, parent);
      return +(point >= range.first && point < range.end);
    },
  },
  life_type_is_scalar: {
    answer: ({"ro.type_flags": flags}, type) => +(type >= 0 && type < flags.length && (flags[type].value & 64) !== 0),
    columns: {value: [0, 64, 191, 255]},
    total: true,
  },
  life_type_void_or_scalar: {
    answer: ({types}, {"ro.type_flags": flags}, type) =>
      +(type < 0 || at(types, type).kind === VOID || type < flags.length && (flags[type].value & 64) !== 0),
    columns: {value: [0, 64, 191, 255], kind: [VOID, 5]},
  },
  life_tf_holds: {
    list: true,
    columns: {...heldAnswers, "ro.type_flags.value": [0, 1, 2, 4, 253, 255]},
    answer(program, {nodes_prepared: ready, "ro.type_flags": flags}, type) {
      if (type < 0) return false;
      if (ready && type < flags.length) return (flags[type].value & 2) !== 0;
      return loopFunctions.life_holds.answer(program, type);
    },
  },
  life_tf_is_ref: {
    answer({types}, {nodes_prepared: ready, "ro.type_flags": flags}, type) {
      if (type < 0) return 0;
      if (ready && type < flags.length) return flags[type].value & 1;
      return +[REF, TYPE_SLICE].includes(at(types, type).kind);
    },
    columns: {value: [0, 1, 254, 255], kind: [REF, TYPE_SLICE, STRUCT]},
  },
  life_depth: {
    answer({frame, frames, "ro.depths": depths, "ro.functions": functions, "ro.parents": parents}, scope) {
      const inside = scope >= 0 && scope < depths.length;
      if (frame === 0) return inside ? 2 * depths[scope].value : 0;
      const {function_node: node, base} = at(frames, frame);
      const step = limited();
      let declaration = 0;
      for (let i = scope; node >= 0 && i > 0 && at(functions, i).value === node; i = at(parents, i).value) {
        step();
        declaration = at(depths, i).value;
      }
      return inside ? base + 2 * (depths[scope].value - declaration) : base;
    },
  },
  coro_fn_inst_get: {
    answer({"coro.fn_inst_nodes": nodes, "coro.fn_inst_ids": ids}, node) {
      for (let i = nodes.length - 1; i >= 0; i--) if (nodes[i].value === node) return at(ids, i).value;
      return -1;
    },
  },
  life_isl_key_hash_i32: {answer: keyHash, wide: false},
  life_isl_key_hash_i64: {answer: keyHash, wide: true},
  check_global_value: {
    columns: {flags: [0, 0, 1, 1, 2, 5, 1 + 2 ** 40]},
    answer({symbols}, symbol) {
      const step = limited();
      let found = -1;
      for (let i = symbol; i >= 0; i = symbols[i].next) {
        step();
        const flags = BigInt(at(symbols, i).flags);
        if (flags & 2n) return i;
        if (found < 0 && flags & 1n) found = i;
      }
      return found >= 0 ? found : symbol;
    },
  },
  cg_yield_span: {
    answer({coro_inst, coro_spans}, node) {
      const span = coro_inst < 0 || node < 0 ? undefined : coro_spans.find(x => x.node === node);
      return span ? [span.lo, span.hi] : [1, 0];
    },
  },
  cg_coro_tag_info: {
    columns: {flags: [0, 0, 1, HIDDEN, HIDDEN + 1024], type_id: [TYPE_U16, TYPE_U16, 8]},
    answer({"coro.insts": insts, nodes, types}, id) {
      const step = limited();
      let field = at(types, at(insts, id).frame_type).first, offset = 0;
      for (; field >= 0; field = nodes[field].next) {
        step();
        if (at(nodes, field).flags >= HIDDEN) {
          offset = nodes[field].integer;
          break;
        }
      }
      const tag = at(types, insts[id].state_type).first;
      return [offset, tag >= 0 && at(nodes, tag).type_id === TYPE_U16 ? 2 : 1];
    },
  },
  life_build_find_small: {
    answer({build_alts}, {base, size}, root) {
      for (let i = base; i < base + size; i++) if (at(build_alts, i).root === root) return i;
      return -1;
    },
  },
  check_find_binding: {
    answer({binding_work}, {first, count}, parameter) {
      for (let item = first, i = 0; i < count; i++) {
        const binding = at(binding_work, item);
        if (binding.parameter === parameter) return item;
        item = binding.next;
      }
      return -1;
    },
  },
  // An id below -1 names a list of nodes, and another one a type.
  cg_result_count: {
    signed: true, columns: {kind: [0, VOID, TUPLE, TUPLE]},
    answer({nodes, types}, id) {
      const type = kind(types, id);
      return id < -1 || type === TUPLE ? [...parts(nodes, types, id)].length : type === VOID ? 0 : 1;
    },
  },
  cg_result_at: {
    signed: true, columns: {kind: [0, VOID, TUPLE, TUPLE]},
    answer({nodes, types}, id, index) {
      if (id >= -1 && kind(types, id) !== TUPLE) return id;
      let ordinal = 0;
      for (const part of parts(nodes, types, id)) if (ordinal++ === index) return at(nodes, part).type_id;
      return -1;
    },
  },
  source_spmd_find_seen: {
    columns: {"text.value": [97, 97, 98], start: [0, 0, 1, 2, 3, 4, -1], length: [0, 1, 1, 2, 2, 3, -1]},
    answer({text}, seen, normalized) {
      return seen.findIndex(({start, length}) => {
        const end = start + length;
        if (start < 0 || end < start || end > text.length) throw new RangeError(`${start}..${end}`);
        return Buffer.from(text.slice(start, end).map(x => x.value)).equals(normalized);
      });
    },
  },
  ws_bytes_contain: {
    texts: [[0, 1, 5, 6, 7, 9], [0, 1, 1, 2, 2, 3, 8]],
    answer: (_, hay, needle) => needle.length > 0 && hay.includes(needle),
  },
  cg_slot_probe: {columns: {symbol: SYMBOLS}, answer: ({slots}, symbol) => slot(slots, symbol)},
  life_fp_map_get: {
    columns: {"keys.value": SLOTS},
    answer: ({keys, vals}, key) => probe(word(BigInt(key) * 2654435761n), keys.length - 1, i =>
      at(keys, i).value === key ? at(vals, i).value : keys[i].value < 0 ? -1 : undefined),
  },
  life_i32map_get: {
    answer: (_, keys, vals, key) => keys.length === 0 ? -1 :
      probe(mixed(word(BigInt(key) * 11400714819323198485n)), keys.length - 1, i =>
        at(keys, i) < 0 ? -1 : keys[i] === key ? at(vals, i) : undefined),
  },
  life_build_slot: {
    answer: ({build_slots, build_alts}, {table, mask}, root) =>
      probe(mixed(word(BigInt(root) * 1099511628211n)), mask, i => {
        const alt = at(build_slots, table + i).value;
        return alt < 0 || at(build_alts, alt).root === root ? table + i : undefined;
      }),
  },
  // The first parameter is an array, which the capture gives as a record with one field.
  life_walk_set_has: {
    total: true, columns: {gen: [0, 0, 0, 1, 1, 2]},
    answer: ({"": table}, gen, root, type) => table.length > 0 &&
      probe(mixed(word(BigInt(root) * 11400714819323198485n) ^ word(BigInt(type) * 14029467366897019727n)), table.length - 1, i => {
        const s = at(table, i);
        return s.gen !== gen ? false : s.root === root && s.type_id === type ? true : undefined;
      }),
  },
  node_origin: extraField("origin"),
  node_captures: extraField("captures"),
  node_named_results: extraField("named_results"),
  node_coerced_type: extraField("coerced_type"),
  node_expansion_binding: extraField("expansion_binding"),
  thread_queue_declaration: queueDeclaration,
  ws_fn_is_eligible: {
    // Two eligible functions, one with an origin and one with a specialization.
    // The checker reference (the first argument after the program) owns the scan.
    examples: [true, false, false, true].map((result, id) => ({
      args: [null, id], result,
      tables: {
        sources: [], tokens: [], symbols: [{owner: -1}],
        nodes: [0, EXTRA, 0, EXTRA].map(flags => ({kind: 3, right: 0, symbol: 0, token: -1, flags})),
        node_extra_slots: [], node_extra_direct: [0, 1, 0, 2].map(value => ({value})),
        node_extras: [{node: 1, origin: 0}, {node: 3, origin: -1}],
        specializations: [{original: 2}],
      },
    })),
    columns: {...extraColumns, flags: [0, 0, 0, 0, EXTRA, EXTRA, EXTRA + 1, ...excludedWatchFlags],
      kind: [3, 3, 3, 3, 4], right: [-1, 0, 1, 2], symbol: [-1, 0, 1, 2, 4, 7],
      owner: [-1, -1, -1, 0, 1], library: [0, 0, 1], source: [0, 1, 2, 7],
      origin: [-1, -1, 0, 2], original: [0, 1, 2, 3, 6]},
    answer(tables, checker, id) {
      if (id < 0 || id >= tables.nodes.length) return false;
      const {kind, right, symbol, flags, token} = at(tables.nodes, id);
      if (kind !== 3 || right < 0 || symbol < 0) return false;
      if (excludedWatchFlags.some(flag => (BigInt(flag) & BigInt(flags)) !== 0n)) return false;
      if (at(tables.symbols, symbol).owner >= 0 || fromLibrary(tables.tokens, tables.sources, token)) return false;
      if (extra(tables, id, "origin") >= 0) return false;
      return !checker.specializations.some(row => row.original === id);
    },
  },
  node_layout_aux: {columns: {...extraColumns, wide_aux: [-1, 5, 2 ** 40]}, narrow: [WIDE_AUX, WIDE_AUX, WIDE_AUX, WIDE_AUX + 1, -1, 0, 12], answer: layoutAux},
  cg_record_prefix: {
    rows: 16, columns: layoutColumns,
    answer: (tables, id) => layoutSum(tables, id, at(tables.types, id).tail, type => typeSize(tables, type)),
  },
  cg_byte_record_bound: {
    rows: 16, columns: layoutColumns,
    answer(tables, id) {
      const encoded = type => {
        if (type < 0 || type >= tables.types.length) return false;
        const {kind, storage, length_storage} = tables.types[type];
        return storage === 1 || kind === REF && length_storage === 0;
      };
      return Math.max(1, layoutSum(tables, id, -1, type => encoded(type) ? 10 : typeSize(tables, type)));
    },
  },
  cc_queue_declaration: queueDeclaration,
  cc_inline_argument: {
    columns: {...extraColumns, kind: [READ, READ, READ, PARAM], first: [-1, 0, 1, 2, 3], next: [-1, -1, 0, 1, 2, 3], origin: [-1, 0, 1, 2, 3, 4]},
    answer(tables, id) {
      const step = limited(), node = at(tables.nodes, id);
      const copied = i => { const origin = extra(tables, i, "origin"); return origin >= 0 && at(tables.nodes, origin).kind === PARAM; };
      if (node.kind !== READ) return false;
      if (node.first < 0) return copied(id);
      for (let binding = node.first; binding >= 0; binding = at(tables.nodes, binding).next) {
        step();
        if (!copied(binding)) return false;
      }
      return true;
    },
  },
  validation_checkfree: {
    columns: {"nodes.flags": [0, 0, 0, 1, CHECKFREE, CHECKFREE + 1], "nodes.symbol": [-1, 0, 1, 2, 3, 4], owner: [-1, 0, 1, 2, 3, 4]},
    answer({nodes, symbols}, id) {
      for (let depth = 0; id >= 0 && depth < 64; depth++) {
        const {flags, symbol} = at(nodes, id);
        if (Math.floor(flags / CHECKFREE) % 2 === 1) return true;
        if (symbol < 0) return false;
        id = at(symbols, symbol).owner;
      }
      return false;
    },
  },
  cg_inline_argument: {
    columns: {...extraColumns, kind: [PARAM, READ, READ], origin: [-1, 0, 1, 2, 3]},
    answer(tables, id) {
      if (id < 0 || at(tables.nodes, id).kind !== READ) return false;
      const origin = extra(tables, id, "origin");
      return origin >= 0 && at(tables.nodes, origin).kind === PARAM;
    },
  },
  cg_callback_expression: {
    columns: {...extraColumns, kind: [BLOCK, CALL, CALL, FUNCTION_VALUE], origin: [-1, 0, 1, 2, 3], symbol: [-1, 0, 1, 2, 3],
      "symbols.flags": [0, 1, 1, 8, 9, 65], "symbols.node": [-1, 0, 1, 2, 3]},
    answer(tables, id) {
      const {nodes, symbols} = tables, {kind, symbol} = at(nodes, id), value = node => at(nodes, node).kind === FUNCTION_VALUE;
      const origin = kind === BLOCK ? extra(tables, id, "origin") : -1;
      if (origin >= 0) return value(origin);
      if (kind !== CALL) return false;
      if (symbol < 0) return true;
      const {flags, node} = at(symbols, symbol);
      return (flags & (S_FUNCTION | S_BUILTIN)) === S_FUNCTION && node >= 0 && value(node);
    },
  },
  cg_named_result: {
    columns: {...extraColumns, kind: [FUNCTION_VALUE, 3, 3, 3], integer: [0, 1, 2], next: [-1, 0, 1, 2, 3], symbol: [-1, 0, 1, 2],
      named_results: [-1, 0, 1, 2, 3, 4, 5]},
    answer(tables, id, ordinal) {
      const {nodes} = tables, step = limited();
      if (id < 0 || at(nodes, id).kind === FUNCTION_VALUE) return -1;
      for (let binding = extra(tables, id, "named_results"); binding >= 0; binding = at(nodes, binding).next) {
        step();
        if (at(nodes, binding).integer === ordinal) return at(nodes, binding).symbol;
      }
      return -1;
    },
  },
  life_same_path: {
    // Following two wrappers from each side takes five tests. The
    // unbounded code also answers when the fourth, unused row is absent.
    examples: [3, 4].map(count => ({
      args: [2, 2], result: true,
      tables: {
        nodes: [{kind: NAME, symbol: 0}, {kind: UNARY, integer: TIMES, left: 0},
                {kind: UNARY, integer: 49, left: 1}, {kind: 0}].slice(0, count),
        symbols: [{type_id: 0, flags: 0}], types: [{kind: 0}],
      },
    })),
    columns: {kind: [NAME, NAME, UNARY, MEMBER, MEMBER, TYPE_SLICE, STRUCT], integer: [TIMES, 49, 0], symbol: [0, 0, 1, 2, -1],
      flags: [0, MUTABLE, MUTABLE + 1], type_id: [-1, 0, 1, 2, 3], left: [0, 1, 2, 3, 4, 5, 6]},
    answer({nodes, symbols, types}, a, b) {
      const step = limited(), plain = id => id < 0 || ![REF, TYPE_SLICE].includes(at(types, id).kind);
      const inner = node => node.kind === UNARY && [TIMES, 49].includes(node.integer);
      while (a >= 0 && b >= 0) {
        step();
        const x = at(nodes, a);
        if (inner(x)) { a = x.left; continue; }
        const y = at(nodes, b);
        if (inner(y)) { b = y.left; continue; }
        if (x.kind === NAME && y.kind === NAME && x.symbol === y.symbol && x.symbol >= 0) {
          const {type_id: type, flags} = at(symbols, x.symbol);
          return plain(type) || Math.floor(flags / MUTABLE) % 2 === 0;
        }
        if (x.kind !== MEMBER || y.kind !== MEMBER || x.symbol !== y.symbol || !plain(x.type_id) || !plain(y.type_id)) return false;
        a = x.left;
        b = y.left;
      }
      return false;
    },
  },
  cg_sroa_has_padding: {
    // From row 13 on a type can be an array that owns its elements.
    rows: 16,
    columns: {kind: [3, 3, TYPE_ARRAY, STRUCT, ENUM, FUNCTION], storage: [0, 0, 1], array_kind: [0, 1, 2, 3, 4], count: [-1, 2],
      size: [0, 1, 4, 8], first: [-1, 0, 1, 2, 3], next: [-1, -1, 0, 1, 2, 3], type_id: [0, 1, 2, 3, 12, 13, 14, 15, 16],
      flags: [0, 0, 0, 0, 0, PAD]},
    answer({types, nodes}, id) {
      const step = limited(), size = id => {
        if (id < 0 || id >= types.length) return 0;
        const {kind, array_kind: mode, count, storage, size} = types[id];
        if (id >= 13 && kind === TYPE_ARRAY && (OWNING.includes(mode) || mode === 2 && count < 0)) return 24;
        if (kind === 3 && storage === 1 || kind === FUNCTION) return 8;
        return id >= 13 && [TYPE_ARRAY, STRUCT, ENUM].includes(kind) && size === 0 ? 1 : size;
      };
      const whole = size(id);
      let total = 0;
      for (let field = at(types, id).first; field >= 0; field = nodes[field].next) {
        step();
        if (Math.floor(at(nodes, field).flags / PAD) % 2) return true;
        total += size(nodes[field].type_id);
      }
      return total !== whole;
    },
  },
  life_root_relation: {
    // Eight alternatives switch life_find from linear to binary search.
    // The final case stops before reading set 7. The shared count is zero
    // and set 3 declares a count of one.
    examples: [[0, 0, 2], [1, 0, 1], [2, 0, 0], [3, 7, 0]].map(([a, b, result]) => ({
      args: [a, b], result,
      tables: {
        sets: [{first: 0, count: 8}, {first: 8, count: 2}, {first: 9, count: 1}, {first: -1, count: 1}],
        alts: [-(2 ** 31), -2, -1, 0, 1, 7, 9, 2 ** 31 - 1, 1, 8]
          .map((root, i) => ({root, next: i === 7 || i === 9 ? -1 : i + 1})),
      },
    })),
    columns: {first: [0, 0, 1, 2, 3], count: [0, 1, 1, 2, 2, 3], next: [-1, 1, 2, 3, 4], root: [0, 1, 2, 3, 4]},
    answer({sets, alts}, a, b) {
      const step = limited();
      let shared = 0;
      for (let i = at(sets, a).first; i >= 0; i = alts[i].next) {
        step();
        if (findRoot(sets, alts, b, at(alts, i).root) >= 0) shared++;
      }
      return shared === sets[a].count && shared === at(sets, b).count ? 2 : shared > 0 ? 1 : 0;
    },
  },
  cc_slice_type: {
    columns: {kind: [TYPE_SLICE, TYPE_SLICE, TYPE_ARRAY], element: [-1, 0, 1, 2, 3, 4, 5, 6]}, total: true,
    answer: ({types}, element) => types.findIndex(t => t.kind === TYPE_SLICE && t.element === element),
  },
  cg_thread_worker_id: {
    columns: {"thread_workers.value": [0, 1, 2, 3, 4, 5, 6]}, total: true,
    answer: ({thread_workers}, id) => thread_workers.findIndex(w => w.value === id),
  },
  cg_raw_slot: {
    columns: {"results.value": [0, 1, 2, 3], "raw_slots.value": [0, 1, 2, 3, 4, 5, 6]}, total: true,
    answer: ({elements, results, raw_slots}, slot) =>
      +(elements && results.length === 1 && results[0].value === slot || raw_slots.some(x => x.value === slot)),
  },
  source_spmd_find_file: {
    columns: {"path_pool.value": [97, 98], path_start: [0, 1, 2, 3, 4], path_len: [0, 1, 1, 2, 3]},
    answer({files, path_pool}, wanted) {
      for (const [i, {path_start: start, path_len: length}] of files.entries()) {
        if (start + length > path_pool.length) throw new RangeError(`text ${i}`);
        const path = path_pool.slice(start, start + length);
        if (length === wanted.length && path.every((x, k) => x.value === wanted[k])) return i;
      }
      return -1;
    },
  },
  lin_in_trusted: {
    columns: {kind: [3, 3, 17], flags: [0, 1, TRUSTED, TRUSTED + 5]},
    answer(tables, checker) {
      const id = loopFunctions.lin_real_fn.answer(tables, checker);
      return +(id >= 0 && Math.floor(at(tables.nodes, id).flags / TRUSTED) % 2 === 1);
    },
  },
  cc_has_capture: {
    columns: extraColumns,
    answer(tables, id, symbol) {
      const step = limited(), {nodes} = tables;
      for (let i = extra(tables, id, "captures"); i >= 0; i = nodes[i].next) {
        if (at(nodes, i).symbol === symbol) return 1;
        step();
      }
      return 0;
    },
  },
  lin_real_fn: {
    columns: {kind: [3, 3, 17]},
    answer({nodes}, {checking_count, function_node, checking}) {
      for (let i = checking_count - 1; i >= 0; i--) {
        const node = at(checking, i).function_node;
        if (node >= 0 && at(nodes, node).kind === 3) return node;
      }
      return function_node >= 0 && at(nodes, function_node).kind === 3 ? function_node : -1;
    },
  },
  life_par_enc_root: {
    columns: {value: [-1, -7, 0, 3, 5, 2147483647]},
    answer({wl_root_to_src: roots}, root, ids) {
      if (root === 0) return 0;
      if (root < roots.length) {
        const source = at(roots, root).value;
        if (source >= 0) return source;
      }
      const index = ids.indexOf(root);
      return index < 0 ? -1000000000 : -2 - index;
    },
  },
  life_class_slot: {
    columns: {class_frame: [0, 0, 1, 2, 3, 4, 5], class_base: [1, 2, 3, 5]},
    answer({roots, frames, class_roots}, root) {
      const step = limited(), owner = at(roots, root).class_frame, parent = i => at(class_roots, at(roots, i).class_root).class_parent;
      let top = root;
      for (; parent(top) >= 0; top = parent(top)) step();
      const {classes, class_base} = at(frames, owner);
      return ((top - classes) % class_base + class_base) % class_base; // Goose rounds down
    },
  },
  life_target_activation: {
    columns: {class_frame: [-1, 0, 0, 0, 1, 9], active: [0, 1, 1]},
    answer({sets, alts, roots, frames}, target) {
      const step = limited();
      let frame = -1;
      for (let i = at(sets, target).first; i >= 0; i = alts[i].next) {
        step();
        const next = at(roots, at(alts, i).root).class_frame;
        if (next < 0) continue;
        if (!at(frames, next).active || frame >= 0 && frame !== next) return -1;
        frame = next;
      }
      return frame >= 0 ? frames[frame].activation : 0;
    },
  },
  life_mod_map_get: {
    columns: {"h_gen.value": [0, 1, 2, 3]},
    answer: ({h_sym, h_gen, h_slot, cur_gen}, symbol) =>
      probe(word(BigInt(symbol) * 11400714819323198485n) >> 32n, h_sym.length - 1, i =>
        at(h_gen, i).value !== cur_gen ? -1 : at(h_sym, i).value === symbol ? at(h_slot, i).value : undefined),
  },
  lex_float_integer: {
    texts: [[0, 1, 2, 3, 5, 8, 20]], letters: "0123456789xXaFg_",
    answer(_, text) {
      const hex = /^0[xX]/.test(text), digits = /^[0-9a-f_]*/i.exec(String(text).slice(hex ? 2 : 0))[0].replaceAll("_", "");
      return word(BigInt(hex ? `0x${digits || 0}` : /^[0-9]*/.exec(digits)[0] || 0));
    },
  },
  cg_variant_result: {
    columns: {kind: [REF, REF, STRUCT, STRUCT, ENUM], element: [0, 1, 2, 3, 4], flags: [0, VARIABLE, VARIABLE], pool: [-1, 0, 1, 2, 3, 7],
              declaration: [0, 1]},
    answer({types}, natural, target) {
      const step = limited(), kind = id => id < 0 || id >= types.length ? 0 : types[id].kind;
      let from = natural;
      while (kind(from) === REF) { step(); from = types[from].element; }
      if (kind(target) !== ENUM || !(types[target].flags & VARIABLE) || kind(from) !== STRUCT || types[from].pool < 0) return -1;
      return at(types, types[from].pool).declaration === types[target].declaration ? types[from].declaration : -1;
    },
  },
  cg_slot_at: {columns: {symbol: SYMBOLS}, answer: slotAt},
  cg_hoist_find: {
    examples: [
      hoistCase([], [], -1, 17), // The empty table bypasses the first unwrap.
      hoistCase([{kind: NAME, symbol: 4}], [[4, -1], [4, 2], [4, -1], [2, -1]], 2),
      hoistCase([{kind: NAME, symbol: -1}], [[-1, -1]], 0),
      hoistCase([{kind: MEMBER, symbol: 0, left: 1}, {kind: NAME, symbol: 9}], [[9, 0], [9, -1]], 0),
      hoistCase([{kind: UNARY, integer: TIMES, left: 1}, {kind: MEMBER, symbol: 2, left: 2},
                 {kind: UNARY, integer: TIMES, left: 3}, {kind: NAME, symbol: -2}],
                [[-2, -1], [-2, 2], [4, 2]], 1),
      hoistCase([{kind: MEMBER, symbol: -1, left: 123}], [[9, -1]], -1),
      hoistCase([{kind: UNARY, integer: TIMES, left: -(2 ** 31)}], [[9, -1]], -1),
      hoistCase([{kind: MEMBER, symbol: 0, left: 1}, {kind: INDEX}], [[9, 0]], -1),
    ],
    columns: {
      kind: [NAME, NAME, NAME, MEMBER, MEMBER, UNARY, UNARY, INDEX], integer: [TIMES, TIMES, 0],
      symbol: SYMBOLS, sym: SYMBOLS, field: [-1, -1, -1, 0, 1, 2, 3],
    },
    answer({nodes}, {hoists}, expr) {
      if (!hoists.length) return -1;
      let n = unwrap(nodes, expr), field = -1;
      if (n?.kind === MEMBER && n.symbol >= 0) {
        field = n.symbol;
        n = unwrap(nodes, n.left);
      }
      if (n?.kind !== NAME) return -1;
      return hoists.findLastIndex(row => row.sym === n.symbol && row.field === field);
    },
  },
  cg_index_simple_local: {
    examples: [
      // The collision at the end of the sparse table wraps to slot zero.
      localIndex(3, -1, [[3, 37, 1], [-1, 0, 0], [-1, 0, 0], [7, 71, 0]], 37),
      localIndex(0, 0, [[0, 2 ** 40, 1], [-1, 0, 0]], 2 ** 40),
      localIndex(3, 3, [[3, 19, 1], [-1, 0, 0]], 19),
      localIndex(2, 3, [[3, 19, 1], [-1, 12, 1]], 12),
      localIndex(1, 0, [[0, 1, 1], [1, 8, 0], [-1, 0, 0]], -1),
      localIndex(0, 0, [[0, 5, 1]], -1, INT, 32),
      localIndex(0, 0, [[0, 5, 1]], -1, FUNCTION),
    ],
    columns: {
      "nodes.kind": [NAME, NAME, NAME, NAME, UNARY], symbol: SYMBOLS, type_id: [-1, 0, 1, 2, 3, 7],
      "types.kind": [INT, INT, INT, FUNCTION, REF, TYPE_SLICE], count: [32, 64, 64],
      local: [-1, 0, 1, 2, 3, 7, 2 ** 40], value: [0, 1, 1],
    },
    answer({nodes, types}, body, expr) {
      const {kind, symbol, type_id} = at(nodes, expr);
      if (kind !== NAME || symbol < 0) return -1;
      const item = at(body.slots, slotAt(body, symbol));
      const type = types[type_id];
      return item.value && type?.kind === INT && type.count === 64 ? item.local : -1;
    },
  },
  cg_has_yield: {
    total: true,
    answer({coro_inst, coro_spans}, node) {
      const span = coro_inst < 0 || node < 0 ? undefined : coro_spans.find(x => x.node === node);
      return span !== undefined && span.lo <= span.hi ? 1 : 0;
    },
  },
  library_node: {
    columns: {library: [0, 1]},
    answer: ({nodes, tokens, sources}, node) => fromLibrary(tokens, sources, at(nodes, node).token),
  },
  library_token: {
    columns: {library: [0, 1]},
    answer: ({tokens, sources}, token) => fromLibrary(tokens, sources, token),
  },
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
  const {answer, columns = {}, text, texts, letters = "ab", wide, total, list, signed, narrow, rows: most = 6} = loopFunctions[name];
  const capture = JSON.parse(readFileSync(join(folder, "capture.json"), "utf8"));
  const {projected, params, integer_slices: slices = [], row_slices: rowed = []} = capture.functions[0];
  let seed = 11, faults = 0, cycles = 0;
  const seen = new Map();
  const alone = list && channelOnly(exports, scratch);
  const globals = [a, exports.s, exports.n].filter(x => x).map(x => [x, x.value]);
  const below = n => (seed = seed * 48271 % 2147483647) % n;
  const link = () => below(4) === 0 ? -1 : below(50) === 0 ? [6, -7, 2 ** 31 - 1][below(3)] : below(6);

  function compare(tables, args, record) {
    let expected;
    try {
      expected = [answer(tables, ...args)].flat().map(text64).join();
    } catch (error) {
      if (error instanceof Cycle) { cycles++; return; } // the compiled loop goes around too
      assert(error instanceof RangeError, error);
      assert.throws(() => call(...record), /unreachable|unexpected import call/, `${args}`);
      for (const [global, value] of globals) global.value = value;
      faults++;
      return;
    }
    assert.equal([call(...record)].flat().map(text64).join(), expected, `${args} ${JSON.stringify(tables)}`);
    seen.set(expected, 1 + (seen.get(expected) ?? 0));
  }

  const {examples = []} = loopFunctions[name];
  const randomRounds = 1500;
  for (let round = 0; round < randomRounds + examples.length; round++) {
    if (text) {
      const bytes = Buffer.from(memory.buffer), start = bytes.length - text.lengths[below(text.lengths.length)];
      for (let i = start; i < bytes.length; i++) {
        const from = below(100) ? text.usual : text.other;
        bytes[i] = from.charCodeAt(below(from.length));
      }
      const before = Buffer.from(bytes), view = bytes.subarray(start);
      compare({}, [view], [BigInt(view.length) << 32n | BigInt(start)]);
      assert(bytes.equals(before));
      continue;
    }
    if (texts) { // short texts of two letters
      const bytes = Buffer.from(memory.buffer);
      let start = bytes.length;
      const views = texts.map(lengths => {
        const size = lengths[below(lengths.length)];
        start -= size;
        for (let i = 0; i < size; i++) bytes[start + i] = letters.charCodeAt(below(letters.length));
        return bytes.subarray(start, start + size);
      });
      const before = Buffer.from(bytes);
      compare({}, views, views.map(x => BigInt(x.length) << 32n | BigInt(x.byteOffset)));
      assert(bytes.equals(before));
      continue;
    }
    if (wide !== undefined) { // a hash over a part of a slice, from two words
      const bytes = Buffer.from(memory.buffer), size = wide ? 8 : 4;
      const keys = Array.from({length: below(6)}, () => below(3) ? below(2 ** 31 - 1) - 2 ** 30 : below(9) - 4);
      const start = bytes.length - size * keys.length;
      keys.forEach((x, i) => wide ? bytes.writeBigInt64LE(BigInt(x), start + 8 * i) : bytes.writeInt32LE(x, start + 4 * i));
      const words = [0, 1].map(() => below(9) ? BigInt(below(2 ** 31 - 1)) ** 2n + BigInt(below(9)) : 0n);
      const before = Buffer.from(bytes), range = [below(5) - 1, below(6) - 1];
      compare({}, [...words, keys, ...range],
              [...words, BigInt(keys.length) << 32n | BigInt(start), ...range.map(BigInt)]);
      assert(bytes.equals(before));
      continue;
    }
    if (slices.length && !projected) {
      const bytes = Buffer.from(memory.buffer);
      const lists = params.map(type => type === I64 ? below(5) - 1 : Array.from({length: below(5)}, () => below(4) - 1));
      let start = bytes.length;
      const packed = lists.map(list => {
        if (typeof list === "number") return BigInt(list);
        start -= 4 * list.length;
        list.forEach((x, i) => bytes.writeInt32LE(x, start + 4 * i));
        return BigInt(list.length) << 32n | BigInt(start);
      });
      compare({}, lists, packed);
      continue;
    }
    const {p, bytes, rows, readOnly} = programTables([], [], []);
    const inner = 6001; // the record behind a stored reference
    let headers = 0;
    const example = examples[round];
    if (name === "cg_index_simple_local") {
      const [{name: flag, address}] = capture.globals;
      assert.equal(flag, "cg_wide");
      bytes[address] = round & 1;
    }
    // Write a record and give its fields by name.
    const fill = (at, observed) => Object.fromEntries(observed.map(({name: field, offset, reference, table, type}) => {
      if (!table) { // a single number
        const value = example?.tables[field] ?? (type === 1 ? below(2) : below(9) - 1);
        if (type === 1) bytes.writeUInt8(value, at + offset);
        else if (type === I32) bytes.writeInt32LE(value, at + offset);
        else bytes.writeBigInt64LE(BigInt(value), at + offset);
        return [field, value];
      }
      const shape = table.row === 6 ? [{name: "value", offset: 0, type: 6}] : table.columns;
      const values = example ? example.tables[field] : Array.from({length: below(12) ? most : below(3)}, () => Object.fromEntries(shape.map(({name: column}) => {
        const choice = columns[`${field}.${column}`] ?? columns[column];
        return [column, choice ? choice[below(choice.length)] : link()];
      })));
      if (reference) bytes.writeUInt32LE(inner, at + reference.offset);
      rows(offset, table.mode === "dynamic" ? 1053 + 40 * ++headers : null, table.stride, values,
           shape.map(({name: column, offset: place, type}) => [column, place, {1: 8, 4: 32, 5: 64, 6: 8, 7: 32}[type]]), reference ? inner : at);
      return [field, values];
    }));
    let nextRecord = 7001;
    const lent = new Map((projected.others ?? []).map(({id, observed, bytes: size}) => {
      const at = nextRecord;
      nextRecord += Math.max(1000, size);
      return [id, {at, record: fill(at, observed)}];
    }));
    const tables = fill(p, projected.observed);
    if (name === "life_par_enc_root") {
      // The record holds an inline table, followed in the ABI by a word and a packed i32 slice.
      const ids = Array.from({length: below(7)}, link);
      const addr = 7001;
      ids.forEach((value, i) => bytes.writeInt32LE(value, addr + 4 * i));
      const slice = BigInt(ids.length) << 32n | BigInt(addr);
      readOnly(() => {
        for (const id of [-1, 0, 1, below(9), 2147483647, 2 ** 32 + 1])
          compare(tables, [id, ids], [p, BigInt(id), slice]);
      });
      continue;
    }
    const lists = [], packed = [];
    if (rowed.length) { // a slice of rows and a text
      const [{table: {stride, columns: shape}}] = rowed, count = below(4), size = below(4);
      lists.push(Array.from({length: count}, (_, i) => Object.fromEntries(shape.map(({name: column, offset}) => {
        const value = columns[column][below(columns[column].length)];
        bytes.writeBigInt64LE(BigInt(value), 7001 + stride * i + offset);
        return [column, value];
      }))), Buffer.from(Array.from({length: size}, () => 97 + below(2))));
      bytes.set(lists[1], 8001);
      packed.push(BigInt(count) << 32n | 7001n, BigInt(size) << 32n | 8001n);
    }
    const short = Buffer.from(params.includes(TEXT) && !rowed.length ? Array.from({length: below(4)}, () => 97 + below(2)) : []);
    bytes.set(short, SHORT_TEXT);
    (alone || readOnly)(() => {
      if (example) {
        const {args, result} = example;
        const values = args.map((x, k) => lent.get(params[k + 1])?.record ?? x);
        const words = args.map((x, k) => lent.get(params[k + 1])?.at ?? BigInt(x));
        assert.equal(answer(tables, ...values), result);
        assert.equal(text64(call(p, ...words)), text64(result), `${name}(${args})`);
        return;
      }
      for (let i = 0; i < 6; i++) {
        if (rowed.length) {
          compare(tables, lists, [p, ...packed]);
          continue;
        }
        const args = params.slice(1).map(type => lent.get(type)?.record ?? (type === I32 && narrow ? narrow[below(narrow.length)] : undefined) ?? (type === TEXT ? short : type === 1 ? below(2) : signed ? below(15) - 7 : below(9) - 1));
        const words = args.map((x, k) => lent.get(params[k + 1])?.at ?? (params[k + 1] === 1 ? x
          : params[k + 1] === I32 ? x : params[k + 1] === TEXT ? BigInt(x.length) << 32n | BigInt(SHORT_TEXT) : BigInt(x)));
        compare(tables, args, [p, ...words]);
      }
    });
  }
  // The random tables have to reach different answers and, except for a
  // search that is always in range, a read outside a table.
  assert(seen.size > 1 && [...seen.values()].reduce((x, y) => x + y) > 500, `${name}: ${[...seen]}`);
  assert(faults > 20 || total || name.startsWith("coro_") || name === "cg_yield_span" || text || texts || slices.length, `${name}: ${faults} faults`);
  console.log(name, [...seen.values()].reduce((x, y) => x + y), "answers of", seen.size, "kinds,", faults, "traps and", cycles, "cycles left out");
}
