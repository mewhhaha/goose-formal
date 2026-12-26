import assert from "node:assert/strict";

const IMPORT = 1, FUNCTION = 3, STRUCT = 5, ENUM = 7, ALIAS = 9, VARIABLE = 10, BLOCK = 11, INTEGER = 12,
  FLOATING = 13, STRING = 14, BOOLEAN = 15, NULL = 16, NAME = 17, UNARY = 18, CALL = 20, MEMBER = 21, INDEX = 22, ARRAY = 24, FILL = 25, IF = 27,
  WHILE = 28, FOR = 29, LOOP = 30, MATCH = 31, ARM = 32, RETURN = 33, BREAK = 34, CONTINUE = 35, ASSIGN = 36,
  FUNCTION_VALUE = 43, CAST = 45, EMPTY = 47, MULTIPLE = 51, DEFER = 59, YIELD = 62, RANGE = 46, CONST_FOR = 53, CONST_IF = 60, MINUS = 22;
const PLAIN = [INTEGER, FLOATING, STRING, BOOLEAN, NULL, EMPTY];
const STAR = 23, REFERENCE = 49, TAIL = 64, DEFAULT = 1 << 24, SLICE = 6, REF = 7, OPTIONAL = 2;
const EARLY = 1 << 25, DIVERGES = 2 ** 36, BUILTIN = 64, LINEAR = 8, TYPE_ARRAY = 5, TYPE_STRUCT = 8;
const VOID = 1, BOOL = 2, INT = 3, FLOAT = 4, TYPE_ENUM = 9, UNSIGNED = 1, BOUND = 1 << 28, GLOBAL = 2, MUTABLE = 8, CAPTURE = 128;
const TYPE_FN = 10, TYPE_TUPLE = 13, PAD = 1 << 19, ROOT = 2 ** 43;
const LINKS = ["first", "last", "next", "left", "right", "third"];

// Read a row as the emitted code does, which traps outside the table.
function at(rows, i) {
  if (i < 0 || i >= rows.length) throw new RangeError(`row ${i}`);
  return rows[i];
}

// Whether a child passes the test, from the first one to the last.
function child(nodes, i, test) {
  for (; i >= 0; i = at(nodes, i).next) if (test(i)) return true;
  return false;
}

function emptySlice({types}, n) {
  return (n.flags & DEFAULT) !== 0 && n.type >= 0 && at(types, n.type).kind === SLICE;
}

function comparedColumns(below) {
  const few = (...values) => values[below(8)] ?? values[0];
  return {count: few(32, 64), declaration: few(1, 2), array: few(0, 1), storage: few(0, 1), length: few(-1, 5),
          pool: few(-1, below(12)), indexType: few(-1, 3, 4)};
}

// Each row beside a few near it, and depths on both sides of the limit.
function pairs(i, rows) {
  const others = [i, i + 1, i - 1, i - 2, i + 5, rows - 1 - i, -1, rows];
  const depths = [0, 0, 60, 64, 65, -1, -(2 ** 62)];
  return others.map((j, k) => [i, j, depths[(i + k + depths.length) % depths.length]]);
}

// Each row at a few depths, which the queries on heap expressions limit to 24.
const depths = i => [[i, 0], [i, 21 + i % 3], [i, 24], [i, 25 + i], [i, -(2 ** 62)]];

// What each query answers, written from its source. The kinds are the
// ones that it tells apart, and one that it does not know. A query that
// loops over children has rows for a long loop: its parent, a child that
// goes on to the next one, and a last child that decides the answer.
export const recursiveQueries = {
  cc_loop_path: {
    kinds: [NAME, MEMBER, UNARY, INDEX],
    answer: function path({nodes}, i) {
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === NAME) return true;
      return n.kind === MEMBER || n.kind === UNARY && n.integer === STAR ? path({nodes}, n.left) : false;
    },
  },
  cg_replayable: {
    kinds: [NAME, INTEGER, MEMBER, UNARY, INDEX, FUNCTION],
    answer: function replay({nodes}, i) {
      if (i < 0) return true;
      const n = at(nodes, i);
      if (n.kind === NAME || n.kind === INTEGER) return true;
      if (n.kind === MEMBER || n.kind === UNARY) return replay({nodes}, n.left);
      return n.kind === INDEX && replay({nodes}, n.left) && replay({nodes}, n.right);
    },
  },
  source_embed_literal: {
    kinds: [STRING, CAST, UNARY, NAME, NAME, VARIABLE], flags: [0],
    symbols: [{node: 0, flags: GLOBAL}, {node: 0, flags: GLOBAL | MUTABLE}, {node: -1, flags: GLOBAL}, {node: 0}],
    columns: below => ({token: below(100000)}),
    numbers: i => [[i, 0], [i, 127], [i, 128], [i, 129]],
    path: [{kind: STRING, token: 43}, {kind: CAST}, "left"],
    // Make the successful path through all three frame copies explicit.
    example: [{kind: VARIABLE, right: 1}, {kind: STRING, token: 79}, {kind: NAME, symbol: 0},
              {kind: UNARY, integer: STAR, left: 2}, {kind: CAST, left: 3}, {kind: NAME, symbol: 1}],
    answer: function literal(tables, i, depth) {
      if (i < 0 || depth > 128) return -1;
      const n = at(tables.nodes, i);
      if (n.kind === STRING) return n.token;
      if (n.kind === CAST || n.kind === UNARY && n.integer === STAR) return literal(tables, n.left, depth + 1);
      if (n.kind !== NAME || n.symbol < 0) return -1;
      const s = at(tables.symbols, n.symbol);
      if (!(s.flags & GLOBAL) || s.flags & MUTABLE || s.node < 0) return -1;
      const decl = at(tables.nodes, s.node);
      return decl.kind === VARIABLE ? literal(tables, decl.right, depth + 1) : -1;
    },
  },
  opt_diverges: {
    kinds: [RETURN, BREAK, CONTINUE, CALL, CALL, BLOCK, BLOCK, IF, IF, IF, FUNCTION, FUNCTION_VALUE, NAME],
    flags: [0, 0, 0, EARLY, DIVERGES],
    path: [{kind: RETURN}, {kind: BLOCK}, "last"],
    answer: function diverges({nodes, symbols}, i) {
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.flags === DIVERGES && n.kind !== FUNCTION && n.kind !== FUNCTION_VALUE) return true;
      if (n.kind === RETURN || n.kind === BREAK || n.kind === CONTINUE) return true;
      if (n.kind === CALL && n.symbol >= 0) {
        const s = at(symbols, n.symbol);
        return (s.flags & BUILTIN) !== 0 && (s.index === 4 || s.index === 5);
      }
      if (n.kind === BLOCK && n.flags !== EARLY && n.last >= 0) return diverges({nodes, symbols}, n.last);
      return n.kind === IF && n.third >= 0 && diverges({nodes, symbols}, n.right) && diverges({nodes, symbols}, n.third);
    },
  },
  // Its rows are types, and it reads the type of a declaration as well.
  type_holds_linear: {
    // It tests every index before it reads, so it never leaves a table.
    total: true,
    kinds: [TYPE_ARRAY, TYPE_ARRAY, TYPE_ARRAY, TYPE_STRUCT, REF], table: "types",
    flags: [0, 0, 0, 0, LINEAR],
    path: [{kind: TYPE_STRUCT, linear: 1}, {kind: TYPE_ARRAY}, "element"],
    answer: function linear({nodes, types}, i) {
      if (i < 0 || i >= types.length) return false;
      const t = types[i];
      if (t.flags & LINEAR) return true;
      if (t.kind === TYPE_STRUCT) {
        if (t.linear) return true;
        const type = nodes[t.declaration]?.type ?? -1;
        return type >= 0 && type < types.length && types[type].linear === 1;
      }
      return t.kind === TYPE_ARRAY && t.element >= 0 && linear({nodes, types}, t.element);
    },
  },
  // These take more numbers. A comparison gets two rows, which are equal
  // more often when they hold few different values, and a depth.
  model_top_const_eq: {
    kinds: [VOID, BOOL, INT, INT, FLOAT, TYPE_ARRAY, TYPE_ARRAY, REF, REF, SLICE, SLICE, TYPE_STRUCT, TYPE_ENUM, 12], table: "types",
    flags: [0, 0, 0, 0, 4, UNSIGNED, BOUND, OPTIONAL], columns: comparedColumns, numbers: pairs,
    path: [{kind: INT}, {kind: REF}, "element"],
    answer: function equal(tables, a, b, depth) {
      if (a === b) return true;
      if (a < 0 || b < 0 || depth > 64) return false;
      const x = at(tables.types, a), y = at(tables.types, b);
      const agree = (...names) => names.every(k => x[k] === y[k]);
      if (!agree("kind")) return false;
      const nested = () => equal(tables, x.element, y.element, depth + 1);
      switch (x.kind) {
        case VOID: case BOOL: return true;
        case INT: return agree("count", "storage", "pool") && x.indexType >= 0 === y.indexType >= 0
          && ((x.flags ^ y.flags) & (UNSIGNED | BOUND)) === 0;
        case FLOAT: return agree("count");
        case TYPE_ARRAY: return agree("array", "count", "length") && nested();
        case REF: return agree("length", "pool") && ((x.flags ^ y.flags) & OPTIONAL) === 0 && nested();
        case SLICE: return nested();
        case TYPE_STRUCT: case TYPE_ENUM: return agree("declaration", "pool");
        default: return false;
      }
    },
  },
  model_may_same_type: {
    kinds: [VOID, INT, INT, FLOAT, TYPE_ARRAY, TYPE_ARRAY, TYPE_ARRAY, TYPE_STRUCT, TYPE_STRUCT, TYPE_ENUM, REF], table: "types",
    flags: [0, 0, 0, 0, 4, UNSIGNED], columns: comparedColumns, numbers: pairs,
    path: [{kind: INT}, {kind: TYPE_ARRAY}, "element"],
    answer: function same(tables, a, b, depth) {
      if (a === b) return true;
      if (a < 0 || b < 0 || depth > 64) return false;
      const {types} = tables, x = at(types, a), y = at(types, b);
      const variants = t => t.kind === TYPE_ENUM || t.kind === TYPE_STRUCT && t.pool >= 0 && at(types, t.pool).kind === TYPE_ENUM;
      const first = variants(x), second = variants(y);
      if (first || second) {
        return first && second && (x.kind !== TYPE_ENUM || y.kind !== TYPE_ENUM || x.declaration === y.declaration);
      }
      if (x.kind !== y.kind) return false;
      if (x.kind === TYPE_STRUCT) return x.declaration === y.declaration;
      if (x.kind === INT) return x.storage !== 0 || y.storage !== 0 || x.count === y.count && ((x.flags ^ y.flags) & UNSIGNED) === 0;
      if (x.kind === FLOAT) return x.count === y.count;
      return x.kind !== TYPE_ARRAY || x.array === y.array && same(tables, x.element, y.element, depth + 1);
    },
  },
  cg_private_place: {
    kinds: [NAME, NAME, MEMBER, MEMBER, INDEX, INDEX, UNARY], flags: [0],
    symbols: [{type: 2}, {type: 1}, {type: -1}, {type: 9}, {type: 2, flags: GLOBAL}, {type: 2, flags: CAPTURE}, {type: 2, owner: 4}, {type: 2}],
    columns: below => ({symbol: below(9) - 1, type: [2, 2, 2, 2, -1, 0, 9][below(7)]}),
    numbers: i => [[3, i], [4, i]],
    path: [{kind: NAME, symbol: 0}, {kind: MEMBER}, "left"],
    answer: function place(tables, owner, i) {
      const {nodes, types, symbols} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      if (types[n.type]?.kind === REF) return false;
      if (n.kind === NAME) {
        const s = symbols[n.symbol];
        return s !== undefined && s.owner === owner && (s.flags & (GLOBAL | CAPTURE)) === 0 && types[s.type]?.kind !== REF;
      }
      return (n.kind === MEMBER || n.kind === INDEX) && place(tables, owner, n.left);
    },
  },
  check_empty_tree: {
    kinds: [ARRAY, ARRAY, BLOCK, IF, MATCH, ARM, NAME],
    loop: [{kind: MATCH}, {kind: ARM, right: 0}, {kind: ARM, right: 1}],
    leaves: [{kind: ARRAY}, {kind: NAME}],
    answer: function empty(tables, i) {
      const {nodes} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === ARRAY) return n.first < 0 && n.right < 0 && !emptySlice(tables, n);
      if (n.kind === BLOCK && n.flags & TAIL) return empty(tables, n.last);
      if (n.kind === IF) return n.third >= 0 && empty(tables, n.right) && empty(tables, n.third);
      return n.kind === MATCH && n.first >= 0 && !child(nodes, n.first, i => !empty(tables, at(nodes, i).right));
    },
  },
  check_branch_array_literal: {
    kinds: [ARRAY, FILL, BLOCK, IF, MATCH, ARM, NAME, NAME, NAME],
    loop: [{kind: MATCH}, {kind: ARM, right: 0}, {kind: ARM, right: 1}],
    leaves: [{kind: NAME}, {kind: FILL}],
    answer: function literal(tables, i) {
      const {nodes} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === ARRAY && n.first < 0 && emptySlice(tables, n)) return false;
      if (n.kind === ARRAY || n.kind === FILL) return true;
      if (n.kind === BLOCK && n.flags & TAIL) return literal(tables, n.last);
      if (n.kind === IF) return literal(tables, n.right) || literal(tables, n.third);
      return n.kind === MATCH && child(nodes, n.first, i => literal(tables, at(nodes, i).right));
    },
  },
  check_proven_nonnull: {
    kinds: [NULL, UNARY, UNARY, BLOCK, IF, MATCH, MATCH, ARM, NAME],
    loop: [{kind: MATCH}, {kind: ARM, right: 0}, {kind: ARM, right: 1}],
    leaves: [{kind: NAME, type: 0}, {kind: NULL, type: 0}],
    answer: function nonnull(tables, i) {
      const {nodes, types} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === NULL) return false;
      if (n.kind === UNARY && n.integer === REFERENCE && n.left >= 0) {
        const type = at(nodes, n.left).type;
        return type >= 0 && at(types, type).kind !== REF || nonnull(tables, n.left);
      }
      if (n.type >= 0 && at(types, n.type).kind === REF && !(at(types, n.type).flags & OPTIONAL)) return true;
      if (n.kind === BLOCK && n.flags & TAIL) return nonnull(tables, n.last);
      if (n.kind === IF) return n.third >= 0 && nonnull(tables, n.right) && nonnull(tables, n.third);
      return n.kind === MATCH && !child(nodes, n.first, i => !nonnull(tables, at(nodes, i).right)) && n.first >= 0;
    },
  },
  // Each call of these keeps a copy of its row in a stack frame.
  check_pattern_literal: {
    kinds: [INTEGER, INTEGER, UNARY, RANGE, RANGE, NAME], path: [{kind: INTEGER}, {kind: RANGE, right: 0}, "left"],
    integers: [MINUS, MINUS, STAR],
    answer: function pattern({nodes}, i) {
      const n = at(nodes, i);
      if (n.kind === INTEGER) return true;
      if (n.kind === UNARY && n.integer === MINUS) return at(nodes, n.left).kind === INTEGER;
      return n.kind === RANGE && pattern({nodes}, n.left) && pattern({nodes}, n.right);
    },
  },
  // These answer a number, which is the token of a row in most cases.
  check_pattern_first: {
    kinds: [INTEGER, NAME, NAME, UNARY, RANGE, RANGE, RANGE], path: [{kind: INTEGER, token: 77}, {kind: RANGE, right: 0}, "left"],
    columns: below => ({token: below(50) - 1, aux: below(5) - 1}),
    answer: function start({nodes}, i) {
      const n = at(nodes, i);
      if (n.kind === RANGE) return start({nodes}, n.left);
      return n.kind === NAME && n.aux > 1 ? n.integer : n.token;
    },
  },
  check_pattern_last: {
    kinds: [INTEGER, NAME, UNARY, RANGE, RANGE], path: [{kind: NAME, token: 78}, {kind: RANGE, left: 0}, "right"],
    columns: below => ({token: below(50) - 1}),
    answer: function end({nodes}, i) {
      const n = at(nodes, i);
      if (n.kind === RANGE) return end({nodes}, n.right);
      return n.kind === UNARY ? end({nodes}, n.left) : n.token;
    },
  },
  check_tail_contains: {
    kinds: [BLOCK, BLOCK, IF, MATCH, ARM, ARM, NAME],
    loop: [{kind: MATCH}, {kind: ARM, right: 0}, {kind: ARM, right: 1}],
    leaves: [{kind: NAME}, {kind: INTEGER}], numbers: i => [[i, i], [i, 0], [i, 1], [i, i - 1], [i, i - 3]],
    answer: function contains({nodes}, i, target) {
      if (i < 0) return false;
      if (i === target) return true;
      const n = at(nodes, i), inner = i => contains({nodes}, i, target);
      if (n.kind === BLOCK && n.flags & TAIL) return inner(n.last);
      if (n.kind === IF) return inner(n.right) || inner(n.third);
      return n.kind === MATCH && child(nodes, n.first, i => at(nodes, i).kind === ARM && inner(at(nodes, i).right));
    },
  },
  check_obvious_void_body: {
    kinds: [BLOCK, BLOCK, IF, MATCH, ARM, WHILE, FOR, CONST_FOR, ASSIGN, MULTIPLE, VARIABLE, EMPTY, RETURN, NAME],
    loop: [{kind: MATCH}, {kind: ARM, right: 0}, {kind: ARM, right: 1}],
    leaves: [{kind: EMPTY}, {kind: NAME}],
    answer: function empty({nodes}, i) {
      if (i < 0) return true;
      const n = at(nodes, i), inner = i => empty({nodes}, i);
      if (n.kind === BLOCK) return !(n.flags & TAIL) || inner(n.last);
      if (n.kind === IF) return inner(n.right) && inner(n.third);
      if (n.kind === MATCH) return !child(nodes, n.first, i => !inner(at(nodes, i).right));
      return [WHILE, FOR, CONST_FOR, ASSIGN, MULTIPLE, VARIABLE, EMPTY].includes(n.kind) || n.kind === RETURN && n.first < 0;
    },
  },
  check_valueless_tail: {
    kinds: [BLOCK, BLOCK, IF, MATCH, ARM, CONST_IF, WHILE, NAME, NAME],
    loop: [{kind: MATCH}, {kind: ARM, right: 0}, {kind: ARM, right: 1}],
    leaves: [{kind: NAME}, {kind: WHILE}],
    answer: function valueless({nodes}, i) {
      if (i < 0) return false;
      const n = at(nodes, i), inner = i => valueless({nodes}, i);
      if (n.kind === FOR || n.kind === WHILE) return true;
      if (n.kind === IF) return n.third < 0 || inner(n.right) || inner(n.third);
      if (n.kind === BLOCK) return !(n.flags & TAIL) || inner(n.last);
      if (n.kind === MATCH) {
        return child(nodes, n.first, i => at(nodes, i).kind === ARM ? inner(at(nodes, i).right) : at(nodes, i).kind === CONST_IF && inner(i));
      }
      return n.kind === CONST_IF && (inner(n.right) || inner(n.third));
    },
  },
  cg_index_effects: {
    kinds: [CALL, STRING, BLOCK, IF, MATCH, LOOP, WHILE, FOR, RETURN, ASSIGN, VARIABLE, ...Array(40).fill(INDEX)],
    loop: [{kind: ARRAY}, {kind: NAME}, {kind: CALL}],
    answer: function effects(tables, i) {
      const {nodes} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      return [CALL, STRING, BLOCK, IF, MATCH, LOOP, WHILE, FOR, RETURN, ASSIGN, VARIABLE].includes(n.kind)
        || [n.left, n.right, n.third].some(i => effects(tables, i)) || child(nodes, n.first, i => effects(tables, i));
    },
  },
  cc_has_yield: {
    kinds: [YIELD, FUNCTION, FUNCTION_VALUE, STRUCT, ENUM, ALIAS, IMPORT, CALL, CALL, CALL, ...Array(12).fill(BLOCK)],
    loop: [{kind: BLOCK}, {kind: NAME}, {kind: YIELD}],
    answer: function yields(tables, i) {
      const {nodes} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === YIELD) return true;
      if ([FUNCTION, FUNCTION_VALUE, STRUCT, ENUM, ALIAS, IMPORT].includes(n.kind)) return false;
      return child(nodes, n.first, i => yields(tables, i)) || yields(tables, n.left) || yields(tables, n.right)
        || n.kind !== CALL && yields(tables, n.third);
    },
  },
  opt_has_defer: {
    kinds: [DEFER, INTEGER, NAME, EMPTY, CONTINUE, FUNCTION, FUNCTION_VALUE, ...Array(12).fill(BLOCK)],
    loop: [{kind: BLOCK}, {kind: EMPTY}, {kind: DEFER}],
    answer: function defers(tables, i) {
      const {nodes} = tables;
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === DEFER) return true;
      if (n.kind >= INTEGER && n.kind <= NAME || [EMPTY, CONTINUE, FUNCTION, FUNCTION_VALUE].includes(n.kind)) return false;
      return child(nodes, n.first, i => defers(tables, i)) || [n.left, n.right, n.third].some(i => defers(tables, i));
    },
  },
  // These pass a depth to their children. The second one has another loop,
  // over the arguments of a few builtin functions.
  cg_heap_expr_mentions_global: {
    kinds: [INTEGER, NAME, NAME, NAME, EMPTY, BLOCK, BLOCK, CALL, IF, FUNCTION], numbers: depths,
    flags: [0], symbols: [{}, {}, {flags: GLOBAL}, {flags: CAPTURE}],
    loop: [{kind: BLOCK}, {kind: BLOCK}, {kind: NAME, symbol: 2}], path: [{kind: INTEGER}, {kind: BLOCK}, "left"],
    answer: function mentions(tables, i, depth) {
      const {nodes, symbols} = tables;
      if (i < 0 || depth > 24) return true;
      const n = at(nodes, i);
      if (n.kind === NAME) return ((symbols[n.symbol]?.flags ?? 0) & GLOBAL) !== 0;
      if (PLAIN.includes(n.kind)) return false;
      return [n.left, n.right, n.third].some(i => i >= 0 && mentions(tables, i, depth + 1))
        || child(nodes, n.first, i => mentions(tables, i, depth + 1));
    },
  },
  cg_heap_expr_has_call_or_mut: {
    kinds: [INTEGER, NAME, EMPTY, CALL, CALL, CALL, CALL, BLOCK, IF, MEMBER, MEMBER, ASSIGN], numbers: depths, flags: [0],
    symbols: [{flags: BUILTIN, index: 0}, {flags: BUILTIN, index: 39}, {flags: BUILTIN, index: 1}, {index: 3}],
    loop: [{kind: CALL, symbol: 1}, {kind: BLOCK}, {kind: DEFER}], path: [{kind: NAME}, {kind: MEMBER}, "right"],
    answer: function calls(tables, i, depth) {
      const {nodes, symbols} = tables;
      if (i < 0 || depth > 24) return true;
      const n = at(nodes, i);
      if (PLAIN.includes(n.kind) || n.kind === NAME) return false;
      const listed = () => child(nodes, n.first, i => calls(tables, i, depth + 1));
      if (n.kind === CALL) {
        const s = n.symbol >= 0 ? at(symbols, n.symbol) : {flags: 0};
        const plain = [0, 3, 4, 5, 6, 14, 15, 17, 21, 22, 38, 39].includes(s.index);
        return (s.flags & BUILTIN) === 0 || !plain || listed();
      }
      if ([ASSIGN, MULTIPLE, LOOP, WHILE, FOR, DEFER].includes(n.kind)) return true;
      return [n.left, n.right, n.third].some(i => i >= 0 && calls(tables, i, depth + 1)) || listed();
    },
  },
  // These go from a type to those of its fields, which are rows of the nodes.
  cg_snapshot_field: {
    types: [{kind: BOOL}, {kind: SLICE}],
    answer: function snapshot({nodes, types}, i) {
      if (i < 0 || at(types, i).size < 0) return false;
      const t = types[i], inner = i => snapshot({nodes, types}, i);
      if (t.kind === TYPE_STRUCT) {
        const declared = t.declaration >= 0 && at(nodes, t.declaration);
        if (declared && declared.kind === STRUCT && declared.flags === ROOT || t.tail >= 0) return false;
        return !child(nodes, t.first, i => at(nodes, i).flags !== PAD && !inner(at(nodes, i).type));
      }
      if (t.kind === TYPE_ARRAY) return t.array === 0 && inner(t.element);
      if (t.kind === REF) return t.length < 0;
      return [BOOL, FLOAT, SLICE, TYPE_FN].includes(t.kind) || t.kind === INT && t.storage === 0;
    },
  },
  model_zero_is_value: {
    types: [{kind: INT}, {kind: REF}], numbers: i => [[i, 0], [i, 63], [i, 64], [i, 65], [i, -1]],
    answer: function zero({nodes, types}, i, depth) {
      if (i < 0 || depth > 64) return true;
      const t = at(types, i), inner = i => zero({nodes, types}, i, depth + 1);
      if (t.kind === REF) return !!(t.flags & OPTIONAL);
      if (t.kind === INT) return t.indexType < 0;
      if (t.kind === TYPE_ARRAY) return t.array !== 0 || inner(t.element);
      const first = [TYPE_STRUCT, TYPE_ENUM].includes(t.kind) && t.declaration >= 0
        ? at(nodes, t.declaration).first : t.kind === TYPE_TUPLE ? t.first : -1;
      return !child(nodes, first, j => !(at(nodes, j).flags & PAD) && !inner(nodes[j].type));
    },
  },
  cg_from_bytes_needs_check: {
    types: [{kind: INT}, {kind: REF}],
    answer: function check(tables, i) {
      const {types, nodes} = tables;
      if (i < 0 || i >= types.length) return false;
      const t = types[i];
      if (t.kind === REF || t.kind === BOOL || t.kind === TYPE_ENUM) return true;
      if (t.kind === TYPE_ARRAY) return check(tables, t.element);
      if (t.kind !== TYPE_STRUCT && t.kind !== TYPE_TUPLE) return false;
      const first = t.kind === TYPE_STRUCT && t.declaration >= 0 ? at(nodes, t.declaration).first : t.first;
      return child(nodes, first, j => !(at(nodes, j).flags & PAD) && check(tables, nodes[j].type));
    },
  },
  cg_heap_type_has_ref_or_slice: {
    types: [{kind: INT}, {kind: REF}], numbers: i => [[i, 0], [i, i % 12], [i, 12]],
    answer: function refers({nodes, types}, i, depth) {
      if (i < 0 || i >= types.length) return false;
      if (depth >= 12) return true;
      const t = types[i], inner = i => refers({nodes, types}, i, depth + 1);
      if (t.kind === TYPE_ARRAY) return inner(t.element);
      if (t.kind === TYPE_STRUCT || t.kind === TYPE_TUPLE) return child(nodes, t.first, i => at(nodes, i).flags !== PAD && inner(at(nodes, i).type));
      if (t.kind === TYPE_ENUM) return child(nodes, t.first, i => at(nodes, i).type >= 0 && inner(at(nodes, i).type));
      return [REF, SLICE, TYPE_FN].includes(t.kind);
    },
  },
  life_has_generics: {
    types: [{kind: INT}, {kind: 11}], numbers: i => [[i, 0], [i, 16], [i, 17]],
    answer: function generic({nodes, types}, i, depth) {
      if (i < 0) return true;
      if (depth > 16) return false;
      const t = at(types, i), inner = i => generic({nodes, types}, i, depth + 1);
      if ([0, 11, 12].includes(t.kind)) return true;
      if ([REF, TYPE_ARRAY, SLICE].includes(t.kind)) return inner(t.element);
      let field = -1;
      if ((t.kind === TYPE_STRUCT || t.kind === TYPE_ENUM) && t.declaration >= 0) field = at(nodes, t.declaration).first;
      else if (t.kind === TYPE_TUPLE) field = t.first;
      return child(nodes, field, j => !(at(nodes, j).flags & PAD) && inner(nodes[j].type));
    },
  },
  cg_heap_type_can_grow: {
    types: [{kind: INT}, {kind: SLICE, element: 14}], numbers: i => [[i, 0], [i, 11], [i, 12]],
    answer: function grows({nodes, types}, i, depth) {
      if (i < 0 || i >= types.length) return false;
      if (depth >= 12) return true;
      const t = types[i], inner = i => grows({nodes, types}, i, depth + 1);
      if (t.kind === TYPE_ARRAY) return [3, 4].includes(t.array) || inner(t.element);
      if (t.kind === REF || t.kind === SLICE) return inner(t.element);
      if (t.kind === TYPE_STRUCT || t.kind === TYPE_TUPLE) return child(nodes, t.first, i => !(at(nodes, i).flags & PAD) && inner(nodes[i].type));
      if (t.kind === TYPE_ENUM) return child(nodes, t.first, i => at(nodes, i).type >= 0 && inner(nodes[i].type));
      return t.kind === TYPE_FN;
    },
  },
  cg_may_contain_owner: {
    types: [{kind: INT}, {kind: SLICE}], numbers: i => [[i, 0], [i, i % 8], [i, 8], [i, 9]],
    answer: function owner({nodes, types}, i, depth) {
      if (depth > 8 || i < 0 || i >= types.length) return true;
      if (i <= 11) return false;
      const t = types[i], inner = i => owner({nodes, types}, i, depth + 1);
      if ([INT, FLOAT, BOOL, VOID, TYPE_FN].includes(t.kind)) return false;
      if (t.kind === TYPE_ARRAY) {
        return i >= 13 && ([1, 3, 4].includes(t.array) || t.array === 2 && t.count < 0) || inner(t.element);
      }
      if (![TYPE_STRUCT, TYPE_ENUM, TYPE_TUPLE].includes(t.kind)) return true;
      return child(nodes, t.first, i => at(nodes, i).flags !== PAD && inner(at(nodes, i).type));
    },
  },
  cg_field_defaults: {
    types: [{kind: INT}, {kind: SLICE}],
    answer: function defaults({nodes, types}, i) {
      const t = at(types, i), inner = i => defaults({nodes, types}, i);
      if (t.kind === TYPE_ARRAY) return t.array === 0 && t.count > 0 && inner(t.element);
      if (t.kind === TYPE_ENUM) return t.first >= 0 && inner(at(nodes, t.first).type);
      return t.kind === TYPE_STRUCT && child(nodes, t.first, i => at(nodes, i).flags !== PAD && (at(nodes, i).right >= 0 || inner(at(nodes, i).type)));
    },
  },
  operation_unsigned_leaf: {
    types: [{kind: INT}, {kind: INT, flags: UNSIGNED}],
    answer: function unsigned({nodes, types}, i) {
      const t = at(types, i), inner = i => unsigned({nodes, types}, i);
      if (t.kind === INT) return (t.flags & UNSIGNED) !== 0;
      if (t.kind === TYPE_ARRAY) return inner(t.element);
      return t.kind === TYPE_STRUCT && child(nodes, t.first, i => at(nodes, i).flags !== PAD && inner(at(nodes, i).type));
    },
  },
  // Its answer is the row of a growing array, or -1.
  model_resizable_array_in: {
    types: [{kind: INT}, {kind: TYPE_ARRAY, array: 3}], tails: true, numbers: i => [[i, 0], [i, 63], [i, 64], [i, 65], [i, -9]],
    answer: function resizable({nodes, types}, i, depth) {
      if (i < 0 || depth > 64) return -1;
      const t = at(types, i);
      if (t.kind === TYPE_ARRAY) return t.array === 3 || t.array === 4 ? i : -1;
      return t.kind === TYPE_STRUCT && t.tail >= 0 ? resizable({nodes, types}, at(nodes, t.tail).type, depth + 1) : -1;
    },
  },
  type_has_field_defaults: {
    types: [{kind: INT}, {kind: SLICE}],
    answer: function declared({nodes, types}, i) {
      const t = at(types, i), inner = i => declared({nodes, types}, i);
      if (t.kind === TYPE_ARRAY) return t.array === 0 && t.count > 0 && inner(t.element);
      if (t.kind !== TYPE_ENUM && t.kind !== TYPE_STRUCT || t.declaration < 0) return false;
      const {first} = at(nodes, t.declaration);
      if (t.kind === TYPE_ENUM) return first >= 0 && inner(at(nodes, first).type);
      return child(nodes, first, i => at(nodes, i).flags !== PAD && (at(nodes, i).right >= 0 || inner(at(nodes, i).type)));
    },
  },
};

// How compiled code returns a flag or a number.
const result = value => typeof value === "number" ? BigInt(value) : Number(value);

// Types that lead to earlier ones through their element or their fields.
function typeQuery(name, call, programTables, frame) {
  const {types: [inner, last], tails, answer, numbers = i => [[i]]} = recursiveQueries[name];
  let seed = 7, yes = 0, no = 0, faults = 0;
  const below = n => (seed = seed * 48271 % 2147483647) % n;
  const few = (...values) => values[below(8)] ?? values[0];

  function check(nodes, types, from = -1) {
    const {p, readOnly} = programTables(nodes, types, []);
    readOnly(() => {
      for (let i = from; i <= types.length; i++) for (const given of numbers(i)) {
        let expected;
        try {
          expected = answer({nodes, types}, ...given);
        } catch (error) {
          assert(error instanceof RangeError, error);
          assert.throws(() => call(p, ...given.map(BigInt)), /unreachable|unexpected import call/, `numbers ${given}`);
          faults++;
          continue;
        }
        assert.equal(call(p, ...given.map(BigInt)), result(expected), `numbers ${given}`);
        expected === false || expected === -1 ? no++ : yes++;
      }
    }, frame.size * (types.length + 1));
  }

  const node = row => ({kind: 10, flags: 0, first: -1, next: -1, left: -1, right: -1, third: -1, type: -1, ...row});
  const type = row => ({kind: INT, element: -1, count: 1, declaration: -1, first: -1, flags: 0, size: 8, array: 0, storage: 0,
                        length: -1, pool: -1, indexType: -1, tail: -1, ...row});
  // The fields of a type, and a declaration that lists the same ones.
  function record(nodes, fields) {
    const first = fields.length ? nodes.length : -1;
    fields.forEach((f, i) => nodes.push(node({next: i + 1 < fields.length ? nodes.length + 1 : -1, ...f})));
    nodes.push(node({kind: STRUCT, first}));
    return {first, declaration: nodes.length - 1};
  }

  if (name === "life_has_generics") {
    // At depth 16 an absent type still succeeds on the next call.
    // The enum and tuple read different lists even with the same links.
    const fields = [node({type: 0}), node({type: 1}), node({kind: ENUM, first: 0})];
    const links = {first: 1, declaration: 2};
    check(fields, [type({kind: 11}), type({kind: INT}), type({kind: TYPE_ENUM, ...links}),
                   type({kind: TYPE_TUPLE, ...links}), type({kind: 0}), type({kind: 12}),
                   type({kind: REF, element: 6}), type({kind: SLICE})]);
  }

  if (name === "cg_heap_type_can_grow") {
    // Both a one-row cycle and a reference back to an enclosing struct.
    check([], [type({kind: REF, element: 0})]);
    check([node({type: 1})], [type({kind: TYPE_STRUCT, first: 0}), type({kind: REF, element: 0})]);
  }
  if (name === "model_zero_is_value") {
    const nodes = [node({type: 0}), node({type: 1}), node({first: 1})];
    check(nodes, [type({kind: REF}), type({kind: REF, flags: OPTIONAL}), type({kind: INT, indexType: 0}),
                  type({kind: TYPE_STRUCT, first: 0, declaration: 2}), type({kind: TYPE_TUPLE, first: 0, declaration: 2})]);
  }

  for (let round = 0; round < 200; round++) {
    const nodes = [], types = [];
    for (let i = 0; i < 50; i++) {
      const link = () => below(40) ? i - 1 - below(Math.min(i + 1, 6)) : [-1, 1 << 20][below(2)];
      const fields = Array.from({length: below(4)}, () => ({type: link(), flags: few(0, PAD), right: few(-1, -1, -1, 0)}));
      const listed = record(nodes, fields);
      if (below(12) === 0) nodes.at(-1).flags = ROOT;
      if (below(60) === 0) listed.first = 1 << 20;
      if (below(20) === 0) listed.declaration = [-1, 1 << 20][below(2)];
      types.push(type({
        kind: [VOID, BOOL, INT, FLOAT, TYPE_ARRAY, TYPE_ARRAY, TYPE_ARRAY, SLICE, REF, TYPE_FN, TYPE_TUPLE,
               TYPE_ENUM, TYPE_ENUM, TYPE_STRUCT, TYPE_STRUCT, TYPE_STRUCT, TYPE_STRUCT, TYPE_STRUCT][below(18)],
        element: link(), ...listed, count: few(1, 0, -1), size: few(8, 8, 8, -1), array: few(0, 0, 1, 2, 3, 4), storage: few(0, 1),
        length: few(-1, 0), tail: tails ? (below(60) ? listed.first : 1 << 20) : few(-1, -1, -1, 0), flags: few(0, 0, UNSIGNED),
      }));
    }
    check(nodes, types);
  }
  // A type with many fields, where the last one decides or does not exist.
  const start = Array.from({length: 14}, () => type(inner));
  for (const end of [13, 14, 1 << 20]) {
    const nodes = [], types = [...start, type(last)];
    const fields = Array.from({length: 700}, (_, i) => ({type: i < 699 ? 13 : end}));
    const list = record(nodes, fields);
    types.push(type({kind: TYPE_STRUCT, ...list, tail: tails ? list.first + 699 : -1}));
    check(nodes, types, 12);
  }
  // A path through many types, from field to field.
  const nodes = [], types = [...start, type(last)];
  const longest = Math.min(700, frame.most - 1);
  while (types.length < longest) {
    const list = record(nodes, [{type: types.length - 1}]);
    types.push(type({kind: TYPE_STRUCT, ...list, tail: tails ? list.first : -1}));
  }
  check(nodes, types);
  assert(yes && no && Boolean(faults) !== Boolean(recursiveQueries[name].total), `one-sided inputs for ${name}`);
  console.log(name, yes, "accepted and", no, "other types,", faults, "out-of-range traps");
}

// A query with stack frames has room for `most` of them below the limit. The
// proof reserves one for each row and one for the last call.
export function recursiveQuery(name, call, programTables, frame = {size: 0, most: Infinity}) {
  if (recursiveQueries[name].types) return typeQuery(name, call, programTables, frame);
  const {kinds, answer, loop, leaves = [], table = "nodes", flags, columns, numbers = i => [[i]], symbols, integers = [STAR, STAR, REFERENCE, REFERENCE],
    path = loop ? null : [{kind: NAME}, {kind: MEMBER, right: 1 << 20}, "left"]} = recursiveQueries[name];
  let seed = 7, yes = 0, no = 0, faults = 0;
  const below = n => (seed = seed * 48271 % 2147483647) % n;
  const fixed = {
    nodes: [-1, 0, 1, 2, 3, 1 << 20].map(type => ({type})),
    types: [{kind: REF, flags: 0}, {kind: REF, flags: OPTIONAL}, {kind: SLICE, flags: 0}],
    symbols: symbols ? symbols.map(s => ({flags: 0, owner: 3, ...s})) : flags ? [{flags: 0, index: 4}, {flags: BUILTIN, index: 3}, {flags: BUILTIN, index: 4}, {flags: BUILTIN, index: 5}] : [],
  };

  function check(rows, from = -1) {
    const blank = Object.fromEntries([...LINKS, "type", ...flags ? ["symbol", "element", "declaration"] : []].map(k => [k, -1]));
    const plain = {count: 0, array: 0, storage: 0, length: -1, pool: -1, indexType: -1};
    const nodes = rows.map(n => ({integer: 0, flags: 0, linear: 0, ...blank, ...plain, ...n}));
    const tables = {...fixed, [table]: nodes};
    const {p, readOnly} = programTables(tables.nodes, tables.types, tables.symbols);
    readOnly(() => {
      for (let i = from; i <= nodes.length; i++) for (const given of numbers(i, nodes.length)) {
        let expected;
        try {
          expected = answer(tables, ...given);
        } catch (error) {
          assert(error instanceof RangeError, error);
          assert.throws(() => call(p, ...given.map(BigInt)), /unreachable|unexpected import call/, `numbers ${given}`);
          faults++;
          continue;
        }
        assert.equal(call(p, ...given.map(BigInt)), result(expected), `numbers ${given}`);
        expected === false || expected === -1 ? no++ : yes++;
      }
    }, frame.size * (nodes.length + 1));
  }

  if (recursiveQueries[name].example) check(recursiveQueries[name].example);
  // Every link leads to an earlier row, is absent, or leaves the table. A
  // query that follows many links gets fewer of them in each row.
  for (let round = 0; round < (loop ? 400 : 60); round++) {
    const nodes = [];
    for (let i = 0; i < 40; i++) {
      const link = () => {
        if (below(loop ? 40 : 12) === 0) return below(4) === 0 ? 1 << 20 : -1;
        return loop && below(3) ? -1 : i - 1 - below(Math.min(i + 1, loop ? 12 : 4));
      };
      nodes.push({
        kind: kinds[below(kinds.length)], integer: integers[below(integers.length + 1)] ?? below(40),
        ...Object.fromEntries(LINKS.map(k => [k, link()])),
        ...loop && {type: below(4) - 1 + (below(60) === 0 ? 9 : 0), flags: (below(2) && TAIL) + (below(2) && DEFAULT)},
        ...flags && {
          flags: flags[below(flags.length)], symbol: below(5) - 1 + (below(60) === 0 ? 9 : 0), element: link(),
          declaration: below(8) - 1, linear: below(6) === 0 ? 1 : 0,
        },
        ...columns?.(below),
      });
    }
    check(nodes);
  }
  if (loop) {
    // A loop over many children, where the last one decides or leads
    // outside the table.
    const [parent, step, last] = loop;
    for (const end of [step, last, {...step, next: 1 << 20}]) {
      const nodes = [...leaves];
      while (nodes.length < 698) nodes.push({...step, next: nodes.length + 1});
      nodes.push(end, {...parent, first: leaves.length});
      check(nodes, 690);
    }
  }
  if (path) {
    // A path through every row, in both directions.
    const [last, step, link] = path;
    const chain = [last];
    const longest = Math.min(700, frame.most - 1);
    while (chain.length < longest) chain.push({...step, [link]: chain.length - 1});
    check(chain);
    check(chain.map((_, i) => i === longest - 1 ? last : {...step, [link]: i + 1}));
  }
  assert(yes && no && Boolean(faults) !== Boolean(recursiveQueries[name].total), `one-sided inputs for ${name}`);
  console.log(name, yes, "accepted and", no, "other rows,", faults, "out-of-range traps");
}
