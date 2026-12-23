import assert from "node:assert/strict";

const MINUS = 22, PLUS = 21, BITNOT = 48, GLOBAL = 2, MUTABLE = 8;
// Rows that are not names keep other numbers in the symbol column.
const OTHER = 1 << 20;
const VARIABLE = 10, INTEGER = 12, FLOAT = 13, NAME = 17, UNARY = 18, BINARY = 19;

// Types 10 and 11 are f32 and f64. A row of kind 4 is an alias of one.
const floating = (types, id) => id === 10 || id === 11 || id > 11 && types[id].kind === 4;

// Answer straight from the definition, with the same limit on the depth.
export function constant({nodes, types, symbols}, i, depth) {
  if (i < 0 || depth > 64) return false;
  const n = nodes[i], next = row => constant({nodes, types, symbols}, row, depth + 1);
  if (n.kind === FLOAT || n.kind === INTEGER) return true;
  if (n.kind === NAME && n.symbol >= 0) {
    const s = symbols[n.symbol];
    return s.node >= 0 && (s.flags & MUTABLE) === 0 && nodes[s.node].kind === VARIABLE && nodes[s.node].left < 0
      && ((s.flags & GLOBAL) !== 0 || floating(types, n.type)) && next(nodes[s.node].right);
  }
  if (n.kind === UNARY && n.integer === MINUS) return next(n.left);
  return n.kind === BINARY && next(n.left) && next(n.right);
}

export function floatTree(call, programTables) {
  const node = (kind, more = {}) => ({kind, integer: 0, left: -1, right: -1, symbol: kind === NAME ? -1 : OTHER, type: -1, ...more});
  let yes = 0, no = 0, faults = 0;
  function check(nodes, types, symbols, depths = [0]) {
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      for (let i = -1; i < nodes.length; i++) {
        for (const depth of depths) {
          const answer = constant({nodes, types, symbols}, i, depth);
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

  // Each operator over each pair of leaves, and every symbol shape.
  const nodes = [node(INTEGER, {integer: 7}), node(FLOAT), node(NAME)];
  for (const integer of [PLUS, MINUS, BITNOT, 0]) {
    for (const left of [-1, 0, 1, 2]) nodes.push(node(UNARY, {integer, left}));
  }
  for (const left of [-1, 0, 1, 2]) {
    for (const right of [-1, 0, 1, 2]) nodes.push(node(BINARY, {left, right, integer: PLUS}));
  }
  const symbols = [];
  for (const kind of [VARIABLE, FLOAT]) {
    for (const left of [-1, 0]) {
      for (const right of [-1, 0, 2]) {
        nodes.push(node(kind, {left, right}));
        for (const flags of [0, GLOBAL, MUTABLE, GLOBAL | MUTABLE, -1]) {
          symbols.push({flags, node: nodes.length - 1});
          symbols.push({flags, node: -1});
        }
      }
    }
  }
  const names = nodes.length;
  symbols.forEach((_, symbol) => {
    for (const type of [-1, 5, 10, 13]) nodes.push(node(NAME, {symbol, type}));
  });
  const global = symbols.findIndex(s => s.flags === 0 && s.node >= 0 && nodes[s.node].right === 0);
  types.forEach((_, type) => nodes.push(node(NAME, {symbol: global, type})));
  const end = nodes.length;
  for (let i = names; i < end; i++) nodes.push(node(UNARY, {integer: MINUS, left: i}), node(BINARY, {left: 0, right: i}));
  check(nodes, types, symbols, [0, 1, 62, 63, 64, 65, 1000]);

  // A chain has one node more at every row. Only the first 65 rows fit.
  const chain = [node(FLOAT)];
  while (chain.length < 80) chain.push(node(UNARY, {integer: MINUS, left: chain.length - 1}));
  check(chain, types, [], [0, 1, 40, 64, 65]);
  // A cycle ends at the limit, through a unary, a binary or a name.
  check([node(UNARY, {integer: MINUS, left: 0}), node(FLOAT), node(NAME, {symbol: 0, type: 11}), node(VARIABLE, {right: 2}),
         node(BINARY, {left: 1, right: 2})], types, [{flags: 0, node: 3}]);

  // Rows out of range are read only when the earlier tests allow it.
  const guarded = [node(NAME), node(BINARY, {left: 0, right: 99}), node(FLOAT), node(BINARY, {left: 2, right: 99}),
                   node(NAME, {symbol: 5}), node(UNARY, {integer: PLUS, left: 99}), node(VARIABLE, {right: 2}),
                   node(NAME, {symbol: 0, type: 99}), node(NAME, {symbol: 1, type: 99}), node(NAME, {symbol: 2, type: 99}),
                   node(NAME, {symbol: 3, type: 11})];
  const {p, readOnly} = programTables(guarded, types, [{flags: GLOBAL, node: 6}, {flags: MUTABLE, node: 99}, {flags: 0, node: 6}, {flags: 0, node: 99}]);
  readOnly(() => {
    for (const [i, depth] of [[1n, 0n], [5n, 0n], [8n, 0n], [99n, 65n]]) {
      assert.equal(call(p, i, depth), 0);
      no++;
    }
    assert.equal(call(p, 7n, 0n), 1);
    yes++;
    for (const [i, depth] of [[3n, 0n], [4n, 0n], [9n, 0n], [10n, 0n], [99n, 64n], [1n << 32n, 0n]]) {
      assert.throws(() => call(p, i, depth), /unreachable|unexpected import call/);
      faults++;
    }
  });
  console.log("check_float_constant_tree", yes, "constant and", no, "other trees,", faults, "out-of-range traps");
}
