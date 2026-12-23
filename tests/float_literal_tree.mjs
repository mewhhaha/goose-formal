import assert from "node:assert/strict";
import { literal } from "./literal_tree.mjs";
import { numeric } from "./literal_scalar.mjs";

const PLUS = 21, MINUS = 22, TIMES = 23, DIVIDE = 24, REMAINDER = 25, BITNOT = 48;
const GLOBAL = 2, MUTABLE = 8, TAIL = 64;
const VARIABLE = 10, BLOCK = 11, INTEGER = 12, FLOAT = 13, NAME = 17, UNARY = 18, BINARY = 19, IF = 27;
const INT = 5, UINT = 9, REAL = 10;

const floating = type => type === 10 || type === 11;
const integral = type => type >= 2 && type <= 9;

// Answer straight from the source, with the same limit on the depth.
function floatLiteral({nodes, types, symbols}, i, depth) {
  if (i < 0 || depth > 64) return false;
  const n = nodes[i], next = row => floatLiteral({nodes, types, symbols}, row, depth + 1);
  if (n.kind === FLOAT || n.kind === INTEGER) return true;
  if (n.kind === NAME && n.symbol >= 0 && floating(numeric(types, n.type))) {
    const s = symbols[n.symbol], d = nodes[s.node];
    if (s.node >= 0 && (s.flags & MUTABLE) === 0 && d.kind === VARIABLE && d.left < 0) return next(d.right);
  }
  if (n.kind === BLOCK && (n.flags & TAIL) !== 0) return next(n.last);
  if (n.kind === IF && n.third >= 0) return next(n.right) && next(n.third);
  if (n.kind === UNARY && n.integer === MINUS) return next(n.left);
  if (n.kind !== BINARY || n.integer < PLUS || n.integer > REMAINDER) return false;
  if (!floating(numeric(types, n.type))) return literal(nodes, symbols, i, depth + 1);
  const operand = row => integral(numeric(types, nodes[row].type)) || next(row);
  return operand(n.left) && operand(n.right);
}

export function floatLiteralTree(call, programTables) {
  // Rows that are not names keep other numbers in the symbol column.
  const node = (kind, more = {}) => ({kind, integer: 0, flags: 0, last: -1, left: -1, right: -1, third: -1, symbol: kind === NAME ? -1 : 1 << 20, type: 0, ...more});
  let yes = 0, no = 0, faults = 0;
  function check(nodes, types, symbols, depths = [0]) {
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      for (let i = -1; i < nodes.length; i++) {
        for (const depth of depths) {
          const answer = floatLiteral({nodes, types, symbols}, i, depth);
          assert.equal(call(p, BigInt(i), BigInt(depth)), answer ? 1 : 0, `row ${i} at depth ${depth}`);
          answer ? yes++ : no++;
        }
      }
    });
  }

  const types = [...Array(12)].map((_, id) => ({kind: 0, count: id >= 2 && id <= 9 ? 8 << (id - 2) % 4 : 0, flags: 0, storage: 0}));
  types.push({kind: 4, count: 32, flags: 0, storage: 0}, {kind: 4, count: 64, flags: 0, storage: 0}, {kind: 7, count: 32, flags: 0, storage: 0},
             {kind: 3, count: 16, flags: 0, storage: 0}, {kind: 3, count: 32, flags: 1, storage: 0}, {kind: 3, count: 8, flags: 0, storage: 1},
             {kind: 3, count: 7, flags: 0, storage: 0});

  // Leaves of each sort of type: literals, an unknown name and other names.
  const nodes = [node(INTEGER, {type: INT}), node(FLOAT, {type: REAL}), node(INTEGER, {type: REAL}), node(FLOAT, {type: 0}),
                 node(NAME, {type: UINT}), node(NAME, {type: 11}), node(NAME, {type: 0})];
  const leaves = nodes.length;
  for (const integer of [0, 20, PLUS, MINUS, TIMES, DIVIDE, REMAINDER, 26, BITNOT]) {
    for (let left = -1; left < leaves; left++) nodes.push(node(UNARY, {integer, left}));
    for (let left = 0; left < leaves; left++) {
      for (let right = 0; right < leaves; right++) {
        for (const type of [0, INT, REAL, 13]) nodes.push(node(BINARY, {integer, left, right, type}));
      }
    }
  }
  types.forEach((_, type) => nodes.push(node(BINARY, {integer: PLUS, left: 0, right: 1, type}), node(BINARY, {integer: PLUS, left: 0, right: 0, type}),
    node(NAME, {type}), node(BINARY, {integer: TIMES, left: nodes.length + 2, right: 1, type: REAL}),
    node(BINARY, {integer: TIMES, left: 1, right: nodes.length + 2, type: REAL})));
  for (const flags of [0, TAIL, 1, TAIL | 1, -1]) {
    for (const last of [-1, 0, 1, 6]) nodes.push(node(BLOCK, {flags, last}));
  }
  for (const right of [-1, 1, 6]) {
    for (const third of [-1, 0, 1, 6]) nodes.push(node(IF, {left: 6, right, third}));
  }

  // Every shape of a symbol and its declaration.
  const symbols = [];
  for (const kind of [VARIABLE, FLOAT]) {
    for (const left of [-1, 0]) {
      for (const right of [-1, 1, 6]) {
        nodes.push(node(kind, {left, right}));
        for (const flags of [0, GLOBAL, MUTABLE, GLOBAL | MUTABLE, -1]) {
          symbols.push({flags, node: nodes.length - 1});
          symbols.push({flags, node: -1});
        }
      }
    }
  }
  symbols.forEach((_, symbol) => {
    for (const type of [0, INT, REAL, 13]) nodes.push(node(NAME, {symbol, type}));
  });
  const plain = symbols.findIndex(s => s.flags === 0 && s.node >= 0 && nodes[s.node].right === 1);
  types.forEach((_, type) => nodes.push(node(NAME, {symbol: plain, type})));
  const end = nodes.length;
  for (let i = end - types.length - 40; i < end; i++) {
    nodes.push(node(UNARY, {integer: MINUS, left: i}), node(BINARY, {integer: PLUS, left: 1, right: i, type: REAL}), node(BLOCK, {flags: TAIL, last: i}),
               node(IF, {right: 1, third: i}));
  }
  check(nodes, types, symbols, [0, 1, 62, 63, 64, 65, 1000]);

  // A chain has one node more at every row. Only the first 65 rows fit. The
  // integer check at a row starts one level further down.
  for (const more of [left => ({kind: UNARY, integer: MINUS, left}), last => ({kind: BLOCK, flags: TAIL, last}),
                      left => ({kind: BINARY, integer: PLUS, left, right: 0, type: REAL}), left => ({kind: BINARY, integer: PLUS, left, right: 0, type: INT})]) {
    const chain = [node(INTEGER)];
    while (chain.length < 80) chain.push({...node(0), ...more(chain.length - 1)});
    check(chain, types, [], [0, 1, 40, 63, 64, 65]);
  }
  // A cycle ends at the limit, through a unary, a block, a name or arms.
  check([node(UNARY, {integer: MINUS, left: 0}), node(FLOAT), node(NAME, {symbol: 0, type: 11}), node(VARIABLE, {right: 2}),
         node(BLOCK, {flags: TAIL, last: 4}), node(IF, {right: 1, third: 5})], types, [{flags: 0, node: 3}]);

  // Rows out of range are read only when the earlier tests allow it.
  const guarded = [node(NAME, {type: 99}), node(FLOAT), node(UNARY, {integer: PLUS, left: 99}), node(IF, {right: 0, third: 99}), node(BLOCK, {last: 99}),
                   node(NAME, {symbol: 99, type: INT}), node(NAME, {symbol: 0, type: REAL}), node(BINARY, {left: 99, right: 99, type: 99}),
                   node(IF, {right: 1, third: 99}), node(BLOCK, {flags: TAIL, last: 99}), node(NAME, {symbol: 99, type: REAL}), node(NAME, {symbol: 0, type: 99}),
                   node(NAME, {symbol: 1, type: REAL}), node(BINARY, {integer: PLUS, left: 1, right: 99, type: REAL}),
                   node(BINARY, {integer: PLUS, left: -1, right: 1, type: REAL}), node(BINARY, {integer: PLUS, left: 1, right: 1, type: 99})];
  const {p, readOnly} = programTables(guarded, types, [{flags: MUTABLE, node: 99}, {flags: 0, node: 99}]);
  readOnly(() => {
    for (const [i, depth] of [[0n, 0n], [2n, 0n], [3n, 0n], [4n, 0n], [5n, 0n], [6n, 0n], [7n, 0n], [99n, 65n]]) {
      assert.equal(call(p, i, depth), 0, `row ${i}`);
      no++;
    }
    for (const [i, depth] of [[8n, 0n], [9n, 0n], [10n, 0n], [11n, 0n], [12n, 0n], [13n, 0n], [14n, 0n], [15n, 0n], [99n, 64n], [1n << 32n, 0n]]) {
      assert.throws(() => call(p, i, depth), /unreachable|unexpected import call/, `row ${i}`);
      faults++;
    }
  });
  console.log("check_float_literal_tree", yes, "literal and", no, "other trees,", faults, "out-of-range traps");
}
