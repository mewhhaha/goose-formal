import assert from "node:assert/strict";

const IMPORT = 1, FUNCTION = 3, STRUCT = 5, ENUM = 7, ALIAS = 9, VARIABLE = 10, BLOCK = 11, INTEGER = 12,
  STRING = 14, NULL = 16, NAME = 17, UNARY = 18, CALL = 20, MEMBER = 21, INDEX = 22, ARRAY = 24, FILL = 25, IF = 27,
  WHILE = 28, FOR = 29, LOOP = 30, MATCH = 31, ARM = 32, RETURN = 33, BREAK = 34, CONTINUE = 35, ASSIGN = 36,
  FUNCTION_VALUE = 43, EMPTY = 47, DEFER = 59, YIELD = 62;
const STAR = 23, REFERENCE = 49, TAIL = 64, DEFAULT = 1 << 24, SLICE = 6, REF = 7, OPTIONAL = 2;
const EARLY = 1 << 25, DIVERGES = 2 ** 36, BUILTIN = 64, LINEAR = 8, TYPE_ARRAY = 5, TYPE_STRUCT = 8;
const VOID = 1, BOOL = 2, INT = 3, FLOAT = 4, TYPE_ENUM = 9, UNSIGNED = 1, BOUND = 1 << 28, GLOBAL = 2, CAPTURE = 128;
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
};

export function recursiveQuery(name, call, programTables) {
  const {kinds, answer, loop, leaves = [], table = "nodes", flags, columns, numbers = i => [[i]], symbols,
    path = [{kind: NAME}, {kind: MEMBER, right: 1 << 20}, "left"]} = recursiveQueries[name];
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
        assert.equal(call(p, ...given.map(BigInt)), Number(expected), `numbers ${given}`);
        expected ? yes++ : no++;
      }
    });
  }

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
        kind: kinds[below(kinds.length)], integer: [STAR, STAR, REFERENCE, REFERENCE, below(40)][below(5)],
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
  } else {
    // A path through every row, in both directions.
    const [last, step, link] = path;
    const chain = [last];
    while (chain.length < 700) chain.push({...step, [link]: chain.length - 1});
    check(chain);
    check(chain.map((_, i) => i === 699 ? last : {...step, [link]: i + 1}));
  }
  console.log(name, yes, "accepted and", no, "other rows,", faults, "out-of-range traps");
}
